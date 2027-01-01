// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp: HorizontalReduction
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using BeefLLVM.Transforms.Utils;
using static BeefLLVM.IR.PatternMatch;
using static BeefLLVM.Transforms.Vectorize.SLPUtils;

namespace BeefLLVM.Transforms.Vectorize;

/// The operation of a reduction. (RecurKind, without the kinds that only loops have)
enum ReductionKind
{
	case None;
	case Add, Mul, Or, And, Xor;
	case SMin, SMax, UMin, UMax;
	case FAdd, FMul;
	case FMin, FMax, FMinimum, FMaximum;

	public bool IsIntMinMax => (this >= .SMin) && (this <= .UMax);
	public bool IsMinMax => IsIntMinMax || (this >= .FMin);

	public Opcode Opcode
	{
		get
		{
			switch (this)
			{
			case .Add: return .Add;
			case .Mul: return .Mul;
			case .Or: return .Or;
			case .And: return .And;
			case .Xor: return .Xor;
			case .FAdd: return .FAdd;
			case .FMul: return .FMul;
			default: Runtime.FatalError("no operation");
			}
		}
	}

	/// The intrinsic for two operands.
	public IntrinsicID MinMaxIntrinsic
	{
		get
		{
			switch (this)
			{
			case .SMin: return .Smin;
			case .SMax: return .Smax;
			case .UMin: return .Umin;
			case .UMax: return .Umax;
			case .FMin: return .Minnum;
			case .FMax: return .Maxnum;
			case .FMinimum: return .Minimum;
			case .FMaximum: return .Maximum;
			default: return .None;
			}
		}
	}

	public CmpPredicate MinMaxPredicate => (this == .SMin) ? .ISLT : (this == .SMax) ? .ISGT : (this == .UMin) ? .IULT : .IUGT;

	/// The intrinsic that combines all elements of a vector.
	public IntrinsicID ReductionIntrinsic
	{
		get
		{
			switch (this)
			{
			case .Add: return .VectorReduceAdd;
			case .Mul: return .VectorReduceMul;
			case .Or: return .VectorReduceOr;
			case .And: return .VectorReduceAnd;
			case .Xor: return .VectorReduceXor;
			case .SMin: return .VectorReduceSmin;
			case .SMax: return .VectorReduceSmax;
			case .UMin: return .VectorReduceUmin;
			case .UMax: return .VectorReduceUmax;
			case .FAdd: return .VectorReduceFadd;
			case .FMul: return .VectorReduceFmul;
			case .FMin: return .VectorReduceFmin;
			case .FMax: return .VectorReduceFmax;
			case .FMinimum: return .VectorReduceFminimum;
			case .FMaximum: return .VectorReduceFmaximum;
			case .None: return .None;
			}
		}
	}
}

/// Model horizontal reductions. A horizontal reduction is a tree of reduction instructions that has values that can be put into a vector as its
/// leaves. For example:
///
/// mul mul mul mul
///  \  /    \  /
///   +       +
///    \     /
///       +
/// This tree has "mul" as its leaf values and "+" as its reduction instructions. A reduction can feed into a store or a binary operation feeding
/// a phi.
class HorizontalReduction : SLPBase
{
	const int cRegMaxNumber = 4, cRedValsMaxNumber = 128;

	/// Values and how often each of them occurs, in the order in which they were found.
	class ValueCounts
	{
		public List<Value> mValues = new .() ~ delete _;
		public Dictionary<Value, int> mCounts = new .() ~ delete _;

		public int Count => mValues.Count;
		public int this[Value value] => mCounts.TryGetValue(value, let count) ? count : 0;

		public void Add(Value value)
		{
			if (mCounts.TryAdd(value, 1))
				mValues.Add(value);
			else
				mCounts[value]++;
		}

		public void Clear()
		{
			mValues.Clear();
			mCounts.Clear();
		}
	}

	/// Reduced values with the same key and subkey.
	class KeyGroup
	{
		public int mKey;
		public List<int> mSubKeys = new .() ~ delete _;
		public List<ValueCounts> mValues = new .() ~ DeleteContainerAndItems!(_);
	}

	/// The part of the candidates that is tried. Its width shrinks when nothing of this width fits.
	class Window
	{
		public int mStart, mPos, mWidth, mPreviousWidth;
		public bool mCheckForReusedReductionOps;
	}

	BoUpSLP mR;
	TargetBuilder mBuilder ~ delete _;
	/// The reduction operations. A minimum or maximum with a compare has two lists: that of the compares comes first.
	List<List<Value>> mReductionOps = new .() ~ DeleteContainerAndItems!(_);
	/// List of possibly reduced values.
	List<List<Value>> mReducedVals = new .() ~ DeleteContainerAndItems!(_);
	/// Maps reduced value to the corresponding reduction operation.
	Dictionary<Value, List<Instruction>> mReducedValsToOps = new .() ~ DeleteDictionaryAndValues!(_);
	WeakValue mRoot = new .(null) ~ delete _;
	ReductionKind mKind;
	/// Checks if the optimization of original scalar identity operations on matched horizontal reductions is enabled and allowed.
	bool mIsSupportedIdentityOp;
	/// The minimum number of the reduced values.
	int mReductionLimit;
	/// Contains vector values for reduction including their scale factor and signedness.
	List<VectorValueAndScale> mVectorValues = new .() ~ delete _;
	bool mAnyBoolLogicOp;
	bool mIsCmpSelMinMax;

	public this(BoUpSLP r) : base(r)
	{
		mR = r;
		mReductionLimit = mOptions.mVectorizeNonPowerOf2 ? 3 : 4;
	}

	public this(BoUpSLP r, Instruction inst, Span<Value> operands) : base(r)
	{
		mR = r;
		mReductionLimit = 2;
		mRoot.Set(inst);
		mKind = KindOf(inst);
		mReductionOps.Add(new .() { inst });
		let values = new List<Value>();
		values.AddRange(operands);
		mReducedVals.Add(values);
		for (let value in operands)
			ListOf(mReducedValsToOps, value).Add(inst);
	}

	static bool IsBool(IRType type) => type.ScalarType.IsIntegerOf(1);

	static bool IsCmpSelMinMax(Instruction inst) => (inst.mOpcode == .Select) && (inst.GetOperand(0) is CmpInst) && KindOf(inst).IsMinMax;

	/// And/or are potentially poison-safe logical patterns like:
	/// select x, y, false
	/// select x, true, y
	static bool IsBoolLogicOp(Instruction inst) => (inst.mOpcode == .Select) && (Match(inst, m_LogicalAnd()) || Match(inst, m_LogicalOr()));

	/// Checks if instruction is associative and can be vectorized.
	static bool IsVectorizable(ReductionKind kind, Instruction inst, bool isTwoElementReduction = false)
	{
		if (kind == .None)
			return false;
		// Integer ops that map to select instructions or intrinsics are fine. No need to check for associativity, if 2 reduced values.
		if (kind.IsIntMinMax || IsBoolLogicOp(inst) || isTwoElementReduction)
			return true;
		// FP min/max are associative except for NaN and -0.0. We do not have to rule out -0.0 here because the intrinsic semantics do not specify a
		// fixed result for it.
		if ((kind == .FMax) || (kind == .FMin))
			return inst.mFlags.HasFlag(.NoNaNs);
		return (kind == .FMaximum) || (kind == .FMinimum) || inst.IsAssociative;
	}

	/// Poison-safe 'or' takes the form: select X, true, Y. To make that work with the normal operand processing, we skip the true value operand.
	static Value GetRdxOperand(Instruction inst, int index) =>
		inst.GetOperand(((index == 1) && (inst.mOpcode == .Select) && (KindOf(inst) == .Or)) ? 2 : index);

	// New operations

	Value CreateOp(Value lhs, Value rhs, StringView name, bool useSelect)
	{
		switch (mKind)
		{
		case .Or:
			if (useSelect && IsBool(lhs.mType))
				return mBuilder.CreateSelectWithUnknownProfile(lhs, Constant.AllOnesValue(lhs.mType), rhs, "SLP", name);
		case .And:
			if (useSelect && IsBool(lhs.mType))
				return mBuilder.CreateSelectWithUnknownProfile(lhs, rhs, Constant.NullValue(lhs.mType), "SLP", name);
		case .SMax, .SMin, .UMax, .UMin:
			if (useSelect)
			{
				let compare = mBuilder.CreateICmp(mKind.MinMaxPredicate, lhs, rhs, name);
				return mBuilder.CreateSelectWithUnknownProfile(compare, lhs, rhs, "SLP", name);
			}
		default:
		}
		if (mKind.IsMinMax)
			return mBuilder.CreateBinaryIntrinsic(mKind.MinMaxIntrinsic, lhs, rhs);
		return mBuilder.CreateBinOp(mKind.Opcode, lhs, rhs, name);
	}

	/// Creates reduction operation with the current opcode with the IR flags from the reduction operations, dropping nuw/nsw flags.
	Value CreateOp(Value lhs, Value rhs, StringView name)
	{
		// Logical or/and.
		let useSelect = (mReductionOps.Count == 2) || AnyOfOpcode(mReductionOps[0], .Select);
		let op = CreateOp(lhs, rhs, name, useSelect);
		if (mKind.IsIntMinMax && IsOpcode(op, .Select))
		{
			BoUpSLP.PropagateIRFlags(((User)op).GetOperand(0), mReductionOps[0], null, false);
			BoUpSLP.PropagateIRFlags(op, mReductionOps[1], null, false);
			return op;
		}
		BoUpSLP.PropagateIRFlags(op, mReductionOps[0], null, false);
		return op;
	}

	// Kinds

	/// Gets recurrence kind from the specified value.
	public static ReductionKind KindOf(Value value)
	{
		let inst = value as Instruction;
		if (inst == null)
			return .None;
		switch (inst.mOpcode)
		{
		case .Add: return .Add;
		case .Mul: return .Mul;
		case .And: return .And;
		case .Or: return .Or;
		case .Xor: return .Xor;
		case .FAdd: return .FAdd;
		case .FMul: return .FMul;
		case .Call:
			switch (inst.IntrinsicID)
			{
			case .Maxnum: return .FMax;
			case .Minnum: return .FMin;
			case .Maximum: return .FMaximum;
			case .Minimum: return .FMinimum;
			case .Smax: return .SMax;
			case .Smin: return .SMin;
			case .Umax: return .UMax;
			case .Umin: return .UMin;
			default: return .None;
			}
		case .Select:
		default: return .None;
		}
		if (Match(inst, m_LogicalAnd()))
			return .And;
		if (Match(inst, m_LogicalOr()))
			return .Or;
		// SLP is expected to handle either form of a minimum or maximum: cmp+select or intrinsics.
		if (Match(inst, m_SMax(m_Value(), m_Value())))
			return .SMax;
		if (Match(inst, m_SMin(m_Value(), m_Value())))
			return .SMin;
		if (Match(inst, m_UMax(m_Value(), m_Value())))
			return .UMax;
		if (Match(inst, m_UMin(m_Value(), m_Value())))
			return .UMin;
		// Try harder: look for min/max pattern based on instructions producing same values such as: select ((cmp Inst1, Inst2), Inst1, Inst2).
		// During the intermediate stages of SLP, it's very common to have pattern like this (since OptimizeGatherSequence is run only once at the
		// end):
		// %1 = extractelement <2 x i32> %a, i32 0
		// %2 = extractelement <2 x i32> %a, i32 1
		// %cond = icmp sgt i32 %1, %2
		// %3 = extractelement <2 x i32> %a, i32 0
		// %4 = extractelement <2 x i32> %a, i32 1
		// %select = select i1 %cond, i32 %3, i32 %4
		let compare = inst.GetOperand(0) as CmpInst;
		if (compare == null)
			return .None;
		let lhs = inst.GetOperand(1), rhs = inst.GetOperand(2);
		let left = compare.GetOperand(0), right = compare.GetOperand(1);
		bool IsSameExtract(Value operand, Value selected) => (operand is Instruction) && IsOpcode(selected, .ExtractElement) &&
			((Instruction)operand).IsIdenticalTo((Instruction)selected);
		// TODO: Support inverse predicates.
		if ((left == lhs) && (right is Instruction))
		{
			if (!IsSameExtract(right, rhs))
				return .None;
		}
		else if ((right == rhs) && (left is Instruction))
		{
			if (!IsSameExtract(left, lhs))
				return .None;
		}
		else if (!IsSameExtract(left, lhs) || !IsSameExtract(right, rhs))
			return .None;
		switch (compare.mPredicate)
		{
		case .ISGT, .ISGE: return .SMax;
		case .ISLT, .ISLE: return .SMin;
		case .IUGT, .IUGE: return .UMax;
		case .IULT, .IULE: return .UMin;
		default: return .None;
		}
	}

	/// Get the index of the first operand.
	public static int GetFirstOperandIndex(Instruction inst) => IsCmpSelMinMax(inst) ? 1 : 0;

	/// Expected number of uses for reduction operations/reduced values.
	static bool HasRequiredNumberOfUses(bool isCmpSelMinMax, Instruction inst)
	{
		// Arithmetic reduction operation must be used once only.
		if (!isCmpSelMinMax)
			return inst.HasOneUse;
		// SelectInst must be used twice while the condition op must have single use only.
		return inst.HasNUses(2) && ((inst.mOpcode != .Select) || inst.GetOperand(0).HasOneUse);
	}

	static bool IsGoodForReduction(List<Value> data)
	{
		let inst = data[0] as Instruction;
		return (data.Count > 1) || IsConstant(data[0]) || ((inst != null) && (inst.mOpcode != .Load) && IsValidForAlternation(inst.mOpcode));
	}

	// Matching

	public bool MatchReductionForOperands()
	{
		bool isTwoElementReduction = true;
		for (let values in mReducedVals)
			isTwoElementReduction &= values.Count == 2;
		return IsVectorizable(mKind, (Instruction)mRoot.Value, isTwoElementReduction);
	}

	/// Checks if the operands of the instruction are also reduction operations or should be treated as reduced values.
	void CheckOperands(Instruction inst, List<Value> reducedVals, List<Instruction> reductionOps, int level)
	{
		let first = GetFirstOperandIndex(inst);
		for (int i = first + 1; i >= first; i--)
		{
			let value = GetRdxOperand(inst, i);
			ListOf(mReducedValsToOps, value).Add(inst);
			let op = value as Instruction;
			// If the edge is not an instruction, or it is different from the main reduction opcode or has too many uses - possible reduced value.
			// Also, do not try to reduce const values, if the operation is not foldable.
			if ((op == null) || (level > mOptions.mRecursionMaxDepth) || (KindOf(op) != mKind) || (mIsCmpSelMinMax != IsCmpSelMinMax(op)) ||
				!HasRequiredNumberOfUses(mIsCmpSelMinMax, op) || !IsVectorizable(mKind, op) || (mR.IsAnalyzedReductionRoot(op) && HasOnlyConstantOperands(op)))
				reducedVals.Add(value);
			else
				reductionOps.Add(op);
		}
	}

	static bool HasOnlyConstantOperands(Instruction inst)
	{
		for (let operand in inst.Operands)
		{
			if (!(operand is Constant))
				return false;
		}
		return true;
	}

	static void AddToGroup(List<KeyGroup> groups, int key, int subKey, Value value)
	{
		KeyGroup group = null;
		for (let other in groups)
		{
			if (other.mKey == key)
			{
				group = other;
				break;
			}
		}
		if (group == null)
		{
			groups.Add(group = new .());
			group.mKey = key;
		}
		var position = group.mSubKeys.IndexOf(subKey);
		if (position < 0)
		{
			position = group.mSubKeys.Count;
			group.mSubKeys.Add(subKey);
			group.mValues.Add(new .());
		}
		group.mValues[position].Add(value);
	}

	/// Appends the reduced values of a group, the longest sequences first.
	void AddReducedVals(KeyGroup group)
	{
		let slices = scope List<List<Value>>();
		defer { ClearAndDeleteItems!(slices); }
		for (let counts in group.mValues)
		{
			StableSort.Sort(counts.mValues, scope (a, b) => counts[a] <=> counts[b]);
			let slice = new List<Value>();
			for (let value in counts.mValues)
			{
				for (int i < counts[value])
					slice.Add(value);
			}
			slices.Add(slice);
		}
		StableSort.Sort(slices, scope (a, b) => b.Count <=> a.Count);
		for (let slice in slices)
		{
			if (@slice.Index == 0)
				mReducedVals.Add(new .());
			else if (!IsGoodForReduction(slice))
			{
				let load = slice[0], last = mReducedVals.Back[0];
				if (!IsOpcode(load, .Load) || !IsOpcode(last, .Load) ||
					(ValueTracking.GetUnderlyingObject(((MemoryInst)load).Pointer) != ValueTracking.GetUnderlyingObject(((MemoryInst)last).Pointer)))
					mReducedVals.Add(new .());
			}
			for (int i = slice.Count - 1; i >= 0; i--)
				mReducedVals.Back.Add(slice[i]);
		}
	}

	/// Try to find a reduction tree.
	public bool MatchAssociativeReduction(Instruction root)
	{
		mKind = KindOf(root);
		if (!IsVectorizable(mKind, root))
			return false;
		// Analyze "regular" integer/FP types for reductions - no target-specific types or pointers.
		if (!IsValidElementType(root.mType) || root.mType.IsPointer)
			return false;
		// Though the ultimate reduction may have multiple uses, its condition must have only single use.
		if ((root.mOpcode == .Select) && !root.GetOperand(0).HasOneUse)
			return false;
		mRoot.Set(root);
		// Iterate through all the operands of the possible reduction tree and gather all the reduced values, sorting them by their value id.
		let block = root.mParent;
		mIsCmpSelMinMax = IsCmpSelMinMax(root);
		mReductionOps.Add(new .());
		if (mIsCmpSelMinMax)
			mReductionOps.Add(new .());
		// Try to regroup reduced values so that it gets more profitable to try to reduce them. Values are grouped by their value ids, instructions -
		// by instruction op id and/or alternate op id, plus do extra analysis for loads (grouping them by the distance between pointers) and cmp
		// instructions (grouping them by the predicate).
		let groups = scope List<KeyGroup>();
		defer { ClearAndDeleteItems!(groups); }
		let loadKeys = scope BoUpSLP.LoadKeys(mR);
		let work = scope List<(Instruction inst, int level)>();
		work.Add((root, 0));
		while (!work.IsEmpty)
		{
			let (inst, level) = work.PopBack();
			let values = scope List<Value>();
			let ops = scope List<Instruction>();
			CheckOperands(inst, values, ops, level);
			if (IsCmpSelMinMax(inst))
			{
				mReductionOps[0].Add(inst.GetOperand(0));
				mReductionOps[1].Add(inst);
			}
			else
				mReductionOps[0].Add(inst);
			// Add reduction values. The values are sorted for better vectorization results.
			for (let value in values)
			{
				let (key, subKey) = mR.GenerateKeySubkey(value, scope => loadKeys.KeyOf, false);
				AddToGroup(groups, key, subKey, value);
			}
			for (int i = ops.Count - 1; i >= 0; i--)
				work.Add((ops[i], (ops[i].mParent == block) ? 0 : level + 1));
		}
		// Sort values by the total number of values kinds to start the reduction from the longest possible reduced values sequences.
		for (let group in groups)
			AddReducedVals(group);
		// Sort the reduced values by number of same/alternate opcode and/or pointer operand.
		StableSort.Sort(mReducedVals, scope (a, b) => b.Count <=> a.Count);
		return true;
	}

	// Vectorization

	bool IsNeverPoison(Value value) => ValueTracking.IsGuaranteedNotToBePoison(value, mAssumptions);

	/// The value is the first operand of a poison-safe operation.
	bool IsFirstOfBoolLogicOp(Value value)
	{
		if (!mReducedValsToOps.TryGetValue(value, let ops))
			return false;
		for (let op in ops)
		{
			if (IsBoolLogicOp(op) && (GetRdxOperand(op, 0) == value))
				return true;
		}
		return false;
	}

	/// Combines the result with the previous one, which is null at first.
	Value GetNewVectorizedTree(Value previous, Value next)
	{
		if (previous == null)
			return next;
		var tree = previous, result = next;
		// Update the final value in the reduction.
		mBuilder.mLocation = ((Instruction)mReductionOps[0][0]).DebugLoc;
		if (mAnyBoolLogicOp && (mReducedValsToOps.ContainsKey(tree) || mReducedValsToOps.ContainsKey(result)) && !IsNeverPoison(tree) &&
			!IsFirstOfBoolLogicOp(tree))
		{
			if (IsNeverPoison(result) || IsFirstOfBoolLogicOp(result))
				Swap!(tree, result);
			else
				tree = mBuilder.CreateFreeze(tree);
		}
		return CreateOp(tree, result, "op.rdx");
	}

	void MarkAnalyzed()
	{
		for (let ops in mReductionOps)
		{
			for (let op in ops)
				mR.AnalyzedReductionRoot((Instruction)op);
		}
	}

	/// Try merge consecutive reduced values into a single vectorizable group and check, if they can be vectorized as copyables.
	void MergeReducedVals(List<InstructionsState> states)
	{
		let isTwoGroups = mReducedVals.Count == 2;
		let areTwoSmallGroups = isTwoGroups && (mReducedVals[0].Count == mReducedVals[1].Count) && (mReducedVals[0].Count < mReductionLimit);
		let merged = new List<List<Value>>();
		for (let values in mReducedVals)
		{
			// Loads are not very compatible with undefs.
			if ((values[0] is UndefValue) && (states.IsEmpty || !states.Back.IsValid || (states.Back.Opcode == .Load)))
			{
				merged.Add(new .(values.GetEnumerator()));
				states.Add(.Invalid);
				continue;
			}
			let isAfterUndefs = !merged.IsEmpty && (merged.Back[0] is UndefValue) && IsOpcode(values[0], .Load);
			// Do some copyables analysis only if more than 2 groups exist or they are large enough.
			if (!isAfterUndefs && !areTwoSmallGroups)
			{
				let ops = scope List<Value>();
				if (!merged.IsEmpty)
					ops.AddRange(merged.Back);
				ops.AddRange(values);
				var state = mR.BuildInstructionsState(ops, true, true, true);
				bool isMerged = state.IsValid && state.AreInstructionsWithCopyableElements;
				// For safety, allow split vectorization only if 2 groups are available overall.
				if (!isMerged && isTwoGroups)
				{
					let (main, alt) = BoUpSLP.GetMainAltOpsNoStateVL(ops);
					// Last chance to try to vectorize alternate node.
					if ((main != null) && (alt != null))
					{
						state = .(main, alt);
						isMerged = mR.CanBuildSplitNode(ops, state, scope .(), scope .(), scope .());
					}
				}
				if (isMerged)
				{
					if (merged.IsEmpty)
					{
						merged.Add(new .(ops.GetEnumerator()));
						states.Add(state);
					}
					else
					{
						Assign(merged.Back, ops);
						states.Back = state;
					}
					continue;
				}
			}
			merged.Add(new .(values.GetEnumerator()));
			states.Add(GetSameOpcode(values));
		}
		DeleteContainerAndItems!(mReducedVals);
		mReducedVals = merged;
	}

	/// The largest number of elements that does not need more registers than there are.
	int GetVectorFactor(IRType scalarType, int width)
	{
		var result = GetFloorFullVectorNumberOfElements(scalarType, width);
		let registers = mTarget.GetNumberOfRegisters(true, scalarType);
		var parts = GetNumberOfParts(GetWidenedType(scalarType, result));
		while (parts > registers)
		{
			result = BitFloor(result - 1);
			parts = GetNumberOfParts(GetWidenedType(scalarType, result));
		}
		return (parts > registers / 2) ? BitFloor(result) : result;
	}

	/// Goes on with the next values, or with fewer ones. Returns whether any of the reduction operations is gathered.
	bool AdjustReducedVals(Window window, IRType scalarType, int count, HashSet<Value> ignoreList, bool ignoreValues = false)
	{
		let isAnyGathered = !ignoreValues && mR.IsAnyGathered(ignoreList);
		// Check if any of the reduction ops are gathered. If so, worth trying again with less number of reduction ops.
		if (window.mPreviousWidth == window.mWidth)
			window.mCheckForReusedReductionOps |= isAnyGathered;
		window.mPos++;
		if (window.mPos < count - window.mWidth + 1)
			return isAnyGathered;
		window.mPos = window.mStart;
		window.mWidth--;
		if (window.mWidth > 1)
			window.mWidth = GetVectorFactor(scalarType, window.mWidth);
		return isAnyGathered;
	}

	static int WindowKey(int position, int width) => (position << 32) | width;

	/// Attempt to vectorize the tree found by MatchAssociativeReduction.
	public Value TryToReduce()
	{
		// If there are a sufficient number of reduction values, reduce to a nearby power-of-2. We can safely generate oversized vectors and rely on
		// the backend to split them to legal sizes.
		int numReducedVals = 0;
		bool hasConstantSplat = false;
		for (let values in mReducedVals)
		{
			if (IsGoodForReduction(values))
				numReducedVals += values.Count;
			hasConstantSplat |= (values.Count >= 2) && AllConstant(values) && IsSplat(values);
		}
		if ((numReducedVals < mReductionLimit) && !hasConstantSplat)
		{
			MarkAnalyzed();
			return null;
		}
		let root = (Instruction)mRoot.Value;
		mBuilder = new .(root.Context, mLayout);
		mBuilder.SetInsertPoint(root);
		for (let op in mReductionOps.Back)
			mAnyBoolLogicOp |= IsBoolLogicOp((Instruction)op);
		let ignoreList = scope HashSet<Value>();
		for (let ops in mReductionOps)
		{
			for (let op in ops)
				ignoreList.Add(op);
		}
		// Intersect the fast-math-flags from all reduction operations.
		InstFlags fastMath = .FastMath;
		for (let op in ignoreList)
			BoUpSLP.IntersectFastMath(ref fastMath, op);
		fastMath &= .FastMath;
		mIsCmpSelMinMax = IsCmpSelMinMax(root);
		// Track the reduced values in case if they are replaced by extractelement because of the vectorization.
		let trackedVals = scope Dictionary<Value, WeakValue>();
		defer { ClearWithValues!(trackedVals); }
		for (let values in mReducedVals)
		{
			for (let value in values)
			{
				if (trackedVals.TryAdd(value, ?, var tracked))
					*tracked = new .(value);
			}
		}
		let vectorizedVals = scope Dictionary<Value, int>();
		// List of the values that were reduced in other trees as part of gather nodes and thus requiring extract if fully vectorized in other trees.
		let requiredExtract = scope HashSet<Value>();
		let tree = scope WeakValue(null);
		bool checkForReusedReductionOps = false;
		// Try to vectorize elements based on their type.
		let states = scope List<InstructionsState>();
		MergeReducedVals(states);
		let candidates = scope List<Value>();
		let trackedToOrig = scope Dictionary<Value, Value>();
		for (int i = 0; i < mReducedVals.Count; i++)
		{
			let state = states[i];
			candidates.Clear();
			trackedToOrig.Clear();
			for (let original in mReducedVals[i])
			{
				let value = trackedVals[original].Value;
				// Check if the reduction value was not overriden by the extractelement instruction because of the vectorization and exclude it, if it is
				// not compatible with other values. Also check if the instruction was folded to constant/other value.
				let inst = value as Instruction;
				if (((inst != null) && IsVectorLikeInstWithConstOps(inst) &&
					(!state.IsValid || ((state.GetMatchingMainOpOrAltOp(inst) == null) && !state.IsCopyableElement(inst)))) ||
					(state.IsValid && (inst == null) && !(value is PoisonValue) && !state.IsCopyableElement(value)))
					continue;
				candidates.Add(value);
				trackedToOrig.TryAdd(value, original);
			}
			bool isShuffledExtracts = false;
			// Try to handle shuffled extractelements.
			if (state.IsValid && (state.Opcode == .ExtractElement) && !state.IsAltShuffle && (i + 1 < mReducedVals.Count))
			{
				let common = scope List<Value>(candidates.GetEnumerator());
				for (let original in mReducedVals[i + 1])
				{
					// Check if the reduction value was not overriden by the extractelement instruction because of the vectorization and exclude it, if it
					// is not compatible with other values.
					let value = trackedVals[original].Value;
					if (!IsOpcode(value, .ExtractElement))
						continue;
					common.Add(value);
					trackedToOrig.TryAdd(value, original);
				}
				if (!common.IsEmpty && IsFixedVectorShuffle(common, scope List<int32>(), mAssumptions).HasValue)
				{
					i++;
					Assign(candidates, common);
					isShuffledExtracts = true;
				}
			}
			// Emit code for constant values.
			if ((candidates.Count > 1) && AllConstant(candidates))
			{
				var result = candidates[0];
				for (let value in candidates)
				{
					CountVectorized(vectorizedVals, trackedToOrig[value]);
					if (@value.Index == 0)
						continue;
					result = CreateOp(result, value, "const.rdx");
					if (let inst = result as Instruction)
						mR.AnalyzedReductionRoot(inst);
				}
				tree.Set(GetNewVectorizedTree(tree.Value, result));
				continue;
			}
			int count = candidates.Count;
			if ((count < mReductionLimit) && ((count < 2) || !IsSplat(candidates)))
				continue;
			// Check if we support repeated scalar values processing (optimization of original scalar identity operations on matched horizontal
			// reductions).
			mIsSupportedIdentityOp = (mKind != .Mul) && (mKind != .FMul);
			// Gather same values.
			let sameValues = scope ValueCounts();
			if (mIsSupportedIdentityOp)
			{
				for (let value in candidates)
					sameValues.Add(trackedToOrig[value]);
			}
			// Used to check if the reduced values used same number of times. In this case the compiler may produce better code. E.g. if reduced values
			// are aabbccdd (8 x values), then the first node of the tree will have a node for 4 x abcd + shuffle <4 x abcd>, <0, 0, 1, 1, 2, 2, 3, 3>.
			// Plus, the final reduction will be performed on <8 x aabbccdd>. Instead compiler may build <4 x abcd> tree immediately, + reduction (4 x
			// abcd) * 2.
			// Currently it only handles add/fadd/xor. and/or/min/max do not require this analysis, other operations may require an extra estimation of
			// the profitability.
			bool isSameScaleFactor = false;
			let isReusingScalars = mIsSupportedIdentityOp && (sameValues.Count != count);
			let externallyUsedValues = scope HashSet<Value>();
			if (isReusingScalars)
			{
				isSameScaleFactor = (mKind == .Add) || (mKind == .FAdd) || (mKind == .Xor);
				candidates.Clear();
				for (let value in sameValues.mValues)
				{
					isSameScaleFactor &= sameValues[value] == sameValues[sameValues.mValues[0]];
					candidates.Add(trackedVals[value].Value);
				}
				count = candidates.Count;
				// Have a reduction of the same element.
				if (count == 1)
				{
					let original = trackedToOrig[candidates[0]];
					let uses = sameValues[original];
					tree.Set(GetNewVectorizedTree(tree.Value, EmitScaleForReusedOps(candidates[0], uses)));
					vectorizedVals.TryAdd(original, uses);
					continue;
				}
			}
			let scalarType = candidates[0].mType;
			let maxElements = Math.Clamp(BitFloor(mR.MaxVecRegSize / mR.GetVectorElementSize(candidates[0])), cRedValsMaxNumber,
				cRegMaxNumber * cRedValsMaxNumber);
			let window = scope Window();
			window.mWidth = (!mOptions.mVectorizeNonPowerOf2 || !IsPowerOf2(count + 1)) ? GetVectorFactor(scalarType, count) : count;
			// Restarts vectorization attempt with lower vector factor.
			window.mWidth = window.mPreviousWidth = Math.Min(window.mWidth, maxElements);
			bool isAnyVectorized = false;
			let ignoredCandidates = scope HashSet<int>();
			let values = scope List<Value>();
			while ((window.mPos < count - window.mWidth + 1) && (window.mWidth >= mReductionLimit))
			{
				// Dependency in tree of the reduction ops - drop this attempt, try later.
				if (window.mCheckForReusedReductionOps && (window.mPreviousWidth != window.mWidth) && (window.mStart == 0))
				{
					checkForReusedReductionOps = true;
					break;
				}
				let width = window.mWidth, position = window.mPos;
				window.mPreviousWidth = width;
				Assign(values, ((Span<Value>)candidates).Slice(position, width));
				// Been analyzed already - skip.
				let floor = BitFloor(width);
				if (ignoredCandidates.Contains(WindowKey(position, width)) ||
					((floor != width) && (ignoredCandidates.Contains(WindowKey(position, floor)) ||
						ignoredCandidates.Contains(WindowKey(position + (width - floor), floor)))) || mR.AreAnalyzedReductionVals(values))
				{
					AdjustReducedVals(window, scalarType, count, ignoreList, true);
					continue;
				}
				// Early exit if any of the reduction values were deleted during previous vectorization attempts.
				bool isAnyDeleted = false;
				for (let value in values)
				{
					let inst = value as Instruction;
					isAnyDeleted |= (inst != null) && mR.IsDeleted(inst);
				}
				if (isAnyDeleted)
					break;
				mR.BuildTree(values, ignoreList);
				if (mR.IsTreeTinyAndNotFullyVectorizable(true) || mR.IsLoadCombineReductionCandidate(mKind))
				{
					if (!AdjustReducedVals(window, scalarType, count, ignoreList))
						mR.AnalyzedReductionVals(values);
					continue;
				}
				mR.ReorderTopToBottom();
				// No need to reorder the root node at all for reassociative reduction.
				mR.ReorderBottomToTop(fastMath.HasFlag(.Reassoc) || scalarType.ScalarType.IsInteger || (mReductionLimit > 2));
				// Keep extracted other reduction values, if they are used in the vectorization trees.
				let localExternallyUsed = scope HashSet<Value>();
				// The reduction root is used as the insertion point for new instructions, so set it as externally used to prevent it from being deleted.
				localExternallyUsed.Add(mRoot.Value);
				for (int j < mReducedVals.Count)
				{
					if ((j == i) || (isShuffledExtracts && (j == i - 1)))
						continue;
					for (let value in mReducedVals[j])
					{
						if (value is Instruction)
							localExternallyUsed.Add(trackedVals[value].Value);
					}
				}
				bool IsOutside(int index) => (index < position) || (index >= position + width);
				if (!mIsSupportedIdentityOp)
				{
					// Number of uses of the candidates in the vector of values.
					for (int j < count)
					{
						if (IsOutside(j))
							sameValues.Add(trackedToOrig[candidates[j]]);
					}
				}
				mR.TransformNodes();
				mR.ComputeMinimumValueSizes();
				let treeCost = mR.CalculateTreeCostAndTrimNonProfitable(values);
				// Gather externally used values.
				let visited = scope HashSet<Value>();
				for (int j < count)
				{
					if (!IsOutside(j))
						continue;
					var value = candidates[j];
					if (trackedVals.TryGetValue(value, let tracked))
						value = tracked.Value;
					if (!visited.Add(value))
						continue;
					// Check if the scalar was vectorized as part of the vectorization tree but not the top node.
					if (!values.Contains(value) && mR.IsVectorized(value))
					{
						localExternallyUsed.Add(value);
						continue;
					}
					let original = trackedToOrig[value];
					let numOps = (vectorizedVals.TryGetValue(original, let known) ? known : 0) + sameValues[original];
					if (numOps != mReducedValsToOps[original].Count)
						localExternallyUsed.Add(value);
				}
				// Do not need the list of reused scalars in regular mode anymore.
				if (!mIsSupportedIdentityOp)
					sameValues.Clear();
				for (let value in values)
				{
					if (requiredExtract.Contains(value))
						localExternallyUsed.Add(value);
				}
				mR.BuildExternalUses(localExternallyUsed);
				// Estimate cost.
				let cost = mR.GetTreeCost(treeCost, values, GetReductionCost(values, fastMath));
				if (!cost.IsValid)
					break;
				if (cost >= -mOptions.CostThreshold)
				{
					if (AdjustReducedVals(window, scalarType, count, ignoreList))
						continue;
					mR.AnalyzedReductionVals(values);
					let offset = (window.mPos == window.mStart) ? window.mPos : window.mPos - 1;
					if ((window.mWidth > mReductionLimit) && mR.IsTreeNotExtendable())
					{
						// Add subvectors of VL to the list of the analyzed values.
						for (int vf = GetFloorFullVectorNumberOfElements(scalarType, window.mWidth - 1); vf >= mReductionLimit;
							vf = GetFloorFullVectorNumberOfElements(scalarType, vf - 1))
						{
							if (IsPowerOf2(vf) && (mR.CanonicalGraphSize != mR.TreeSize))
								continue;
							for (int index < window.mWidth - vf)
								ignoredCandidates.Add(WindowKey(offset + index, vf));
						}
					}
					continue;
				}
				mBuilder.mFastMath = fastMath;
				// Emit a reduction. If the root is a select (min/max idiom), the insert point is the compare condition of that select.
				let rootInst = (Instruction)mRoot.Value;
				let insertPoint = mIsCmpSelMinMax ? (Instruction)rootInst.GetOperand(0) : rootInst;
				// Vectorize a tree.
				var vectorized = mR.VectorizeTree(insertPoint, mVectorValues);
				// Update TrackedToOrig mapping, since the tracked values might be updated.
				for (let value in candidates)
				{
					let original = trackedToOrig[value];
					let transformed = trackedVals[original].Value;
					if (transformed != value)
						trackedToOrig.TryAdd(transformed, original);
				}
				mBuilder.SetInsertPoint(insertPoint);
				// To prevent poison from leaking across what used to be sequential, safe, scalar boolean logic operations, the reduction operand must be
				// frozen.
				if (mAnyBoolLogicOp && !IsNeverPoison(vectorized))
					vectorized = mBuilder.CreateFreeze(vectorized);
				// Emit code to correctly handle reused reduced values, if required.
				if (isReusingScalars && !isSameScaleFactor)
					vectorized = EmitReusedOps(vectorized, sameValues, trackedToOrig);
				mVectorValues.Add(.(vectorized, (isReusingScalars && isSameScaleFactor) ? sameValues[sameValues.mValues[0]] : 1,
					(vectorized.mType.ScalarType == scalarType.ScalarType) || mR.IsSignedMinBitwidthRootNode));
				// Count vectorized reduced values to exclude them from final reduction.
				for (let value in values)
				{
					let original = trackedToOrig[value];
					if (mIsSupportedIdentityOp)
					{
						vectorizedVals.TryAdd(original, sameValues[original]);
						continue;
					}
					CountVectorized(vectorizedVals, original);
					if (!mR.IsVectorized(value))
						requiredExtract.Add(value);
				}
				window.mPos += width;
				window.mStart = window.mPos;
				window.mWidth = count - window.mPos;
				if (window.mWidth > 1)
					window.mWidth = GetVectorFactor(scalarType, window.mWidth);
				isAnyVectorized = true;
			}
			if (isReusingScalars && !isAnyVectorized)
			{
				for (let original in sameValues.mValues)
				{
					let uses = sameValues[original];
					tree.Set(GetNewVectorizedTree(tree.Value, EmitScaleForReusedOps(trackedVals[original].Value, uses)));
					vectorizedVals.TryAdd(original, uses);
				}
			}
		}
		if (!mVectorValues.IsEmpty)
			tree.Set(GetNewVectorizedTree(tree.Value, EmitReduction(mRoot.Value.mType)));
		if (tree.Value == null)
		{
			if (!checkForReusedReductionOps)
				MarkAnalyzed();
			return null;
		}
		return FinishReduction(tree.Value, trackedVals, vectorizedVals);
	}

	static void CountVectorized(Dictionary<Value, int> vectorized, Value value)
	{
		if (!vectorized.TryAdd(value, 1))
			vectorized[value]++;
	}

	/// Reorder operands of bool logical op in the natural order to avoid possible problem with poison propagation. If not possible to reorder (both
	/// operands are originally RHS), emit an extra freeze instruction for the LHS operand.
	/// I.e., if we have original code like this:
	/// RedOp1 = select i1 ?, i1 LHS, i1 false
	/// RedOp2 = select i1 RHS, i1 ?, i1 false
	/// Then, we swap LHS/RHS to create a new op that matches the poison semantics of the original code.
	/// If we have original code like this and both values could be poison:
	/// RedOp1 = select i1 ?, i1 LHS, i1 false
	/// RedOp2 = select i1 ?, i1 RHS, i1 false
	/// Then, we must freeze LHS in the new op.
	void FixBoolLogicalOps(ref Value lhs, ref Value rhs, Instruction op1, Instruction op2, Value tree, bool isInitStep)
	{
		if (!mAnyBoolLogicOp)
			return;
		if (IsBoolLogicOp(op1) && ((!isInitStep && (lhs == tree)) || (GetRdxOperand(op1, 0) == lhs) || IsNeverPoison(lhs)))
			return;
		bool needFreeze = lhs != tree;
		if (IsBoolLogicOp(op2) && ((!isInitStep && (rhs == tree)) || (GetRdxOperand(op2, 0) == rhs) || IsNeverPoison(rhs)))
		{
			// If RedOp2 was used as a second operand - do not swap.
			if ((isInitStep || (rhs != tree)) && (GetRdxOperand(op2, 0) == rhs) &&
				((IsBoolLogicOp(op1) && (GetRdxOperand(op1, 1) == op2)) || IsSecondOfBoolLogicOp(op2)))
				needFreeze = false;
			else
			{
				Swap!(lhs, rhs);
				return;
			}
		}
		if (needFreeze)
			lhs = mBuilder.CreateFreeze(lhs);
	}

	bool IsSecondOfBoolLogicOp(Instruction inst)
	{
		for (let ops in mReductionOps)
		{
			for (let op in ops)
			{
				if (IsBoolLogicOp((Instruction)op) && (GetRdxOperand((Instruction)op, 1) == inst))
					return true;
			}
		}
		return false;
	}

	/// Need to add extra arguments and not vectorized possible reduction values.
	Value FinishReduction(Value tree, Dictionary<Value, WeakValue> trackedVals, Dictionary<Value, int> vectorizedVals)
	{
		let root = mRoot.Value;
		var reductions = scope List<(Instruction op, Value value)>();
		var next = scope List<(Instruction op, Value value)>();
		reductions.Add(((Instruction)root, tree));
		let visited = scope HashSet<Value>();
		for (let values in mReducedVals)
		{
			for (let value in values)
			{
				if (!visited.Add(value))
					continue;
				let ops = mReducedValsToOps[value];
				let numOps = vectorizedVals.TryGetValue(value, let known) ? known : 0;
				for (int i < ops.Count - numOps)
					reductions.Add((ops[i], value));
			}
		}
		// Iterate through all not-vectorized reduction values/extra arguments. Try to avoid dependencies between the scalar remainders after
		// reductions.
		bool isInitStep = true;
		while (reductions.Count > 1)
		{
			next.Clear();
			for (int i = 0; i + 1 < reductions.Count; i += 2)
			{
				let op1 = reductions[i].op, op2 = reductions[i + 1].op;
				mBuilder.mLocation = op2.DebugLoc;
				var value1 = reductions[i].value, value2 = reductions[i + 1].value;
				if (trackedVals.TryGetValue(value1, let tracked1))
					value1 = tracked1.Value;
				if (trackedVals.TryGetValue(value2, let tracked2))
					value2 = tracked2.Value;
				// To prevent poison from leaking across what used to be sequential, safe, scalar boolean logic operations, the reduction operand must be
				// frozen.
				FixBoolLogicalOps(ref value1, ref value2, op1, op2, tree, isInitStep);
				next.Add((op1, CreateOp(value1, value2, "op.rdx")));
			}
			if (reductions.Count % 2 == 1)
				next.Add(reductions.Back);
			Swap!(reductions, next);
			isInitStep = false;
		}
		let result = reductions[0].value;
		root.ReplaceAllUsesWith(result);
		// The original scalar reduction is expected to have no remaining uses outside the reduction tree itself. Replace internal uses with poison,
		// and mark for eventual deletion.
		for (let ops in mReductionOps)
		{
			for (let op in ops)
			{
				if (op.HasUses)
					op.ReplaceAllUsesWith(PoisonValue.Get(op.mType));
			}
			mR.RemoveInstructionsAndOperands(ops, mVectorValues);
		}
		return result;
	}

	// Costs

	/// What the reduction operations cost that go away, where other is the cost if that is unknown.
	InstructionCost EvaluateScalarCost(List<Value> values, InstructionCost other)
	{
		let kind = TargetCostKind.RecipThroughput;
		InstructionCost cost = 0;
		// Scalar cost is repeated for N-1 elements.
		int count = values.Count;
		for (let value in values)
		{
			let inst = value as Instruction;
			if (inst == null)
				continue;
			if (count == 1)
				break;
			count--;
			if (value.HasNUsesOrMore(mIsCmpSelMinMax ? 3 : 2))
			{
				cost += other;
				continue;
			}
			InstructionCost scalarCost = 0;
			for (let use in value.Uses)
			{
				let op = (Instruction)use.mUser;
				if (!HasRequiredNumberOfUses(mIsCmpSelMinMax, op))
				{
					scalarCost = .Invalid;
					break;
				}
				if (mKind == .FAdd)
				{
					let fusedCost = mR.CanConvertToFMA(scope Value[](op), GetSameOpcode(scope Value[](op)));
					if (fusedCost.IsValid)
					{
						// Also, exclude scalar fmul cost.
						scalarCost += fusedCost - mTarget.GetInstructionCost(inst, kind);
						continue;
					}
				}
				scalarCost += mTarget.GetInstructionCost(op, kind);
			}
			cost += scalarCost.IsValid ? scalarCost : other;
		}
		return cost;
	}

	/// The cost of another vector operation of fadd, if it can be fused with the multiplication of its operand.
	InstructionCost GetFusedAddCost(List<Value> values, IRType type)
	{
		// Check if the reduction operands can be converted to FMA.
		let ops = scope List<Value>();
		InstFlags fastMath = .FastMath;
		for (let value in values)
		{
			if (!value.HasOneUse)
				return .Invalid;
			BoUpSLP.IntersectFastMath(ref fastMath, value);
			for (let use in value.Uses)
				ops.Add(use.mUser);
		}
		if (!mR.CanConvertToFMA(ops, GetSameOpcode(ops)).IsValid)
			return .Invalid;
		// Calculate actual FMAD cost. Also, exclude vector fmul cost.
		let kind = TargetCostKind.RecipThroughput;
		return mTarget.GetIntrinsicCostWithLimit(.Fmuladd, type, scope IRType[](type, type, type), fastMath & .FastMath, .Invalid, kind) - mTarget.GetArithmeticInstrCost(.FMul, type, kind);
	}

	/// Calculate the cost of a reduction.
	InstructionCost GetReductionCost(List<Value> values, InstFlags fastMath)
	{
		let kind = TargetCostKind.RecipThroughput;
		let scalarType = values[0].mType;
		let width = values.Count;
		let vectorType = mR.ReductionType;
		let reducedType = vectorType.ElementType;
		let id = mKind.MinMaxIntrinsic;
		InstructionCost vectorCost = 0;
		// If all of the reduced values are constant, the vector cost is 0, since the reduction value can be calculated at the compile time.
		if (!AllConstant(values))
		{
			let (rootType, isSigned) = mR.RootNodeTypeWithNoCast ?? (reducedType, true);
			// Require reduction cost if:
			// 1. This type is not a full register type and no other vectors with the same type in the storage (first vector with small type).
			// 2. The storage does not have any vector with full vector use (first vector with full register use).
			if (mVectorValues.IsEmpty)
			{
				if (id != .None)
					vectorCost = mTarget.GetMinMaxReductionCost(id, vectorType, fastMath, kind);
				else if (scalarType.IsFixedVector)
				{
					let lanes = (int)scalarType.NumElements;
					for (int i < width)
					{
						let mask = scope List<int32>();
						GetStrideMask(i, lanes, width, mask);
						vectorCost += mTarget.GetShuffleCost(.PermuteSingleSrc, scalarType.mContext.GetVector(scalarType.ElementType, (.)width), vectorType, mask, kind, 0, null, default);
						vectorCost += mTarget.GetArithmeticReductionCost(mKind.Opcode, scalarType, kind, fastMath);
					}
					vectorCost += mTarget.GetScalarizationOverhead(scalarType, .AllOnes((.)lanes), true, false, kind);
				}
				else if (rootType == reducedType)
					vectorCost = mTarget.GetArithmeticReductionCost(mKind.Opcode, vectorType, kind, fastMath);
				else
					vectorCost = mTarget.GetExtendedReductionCost(mKind.Opcode, !isSigned, reducedType, GetWidenedType(rootType, width), kind);
			}
			else
			{
				// Check if the previous reduction already exists and account it as series of operations + single reduction.
				let rootVectorType = GetWidenedType(rootType, width);
				if (id != .None)
					vectorCost = mTarget.GetIntrinsicCostWithLimit(id, rootVectorType, scope IRType[](rootVectorType, rootVectorType), fastMath, .Invalid, kind);
				else
				{
					let fusedCost = (mKind == .FAdd) ? GetFusedAddCost(values, rootVectorType) : InstructionCost.Invalid;
					vectorCost = fusedCost.IsValid ? fusedCost : mTarget.GetArithmeticInstrCost(mKind.Opcode, rootVectorType, kind);
				}
				if (rootType != reducedType)
				{
					let opcode = (reducedType.ScalarSizeInBits > rootType.ScalarSizeInBits) ? (isSigned ? Opcode.SExt : Opcode.ZExt) : Opcode.Trunc;
					vectorCost += mTarget.GetCastInstrCost(opcode, vectorType, rootVectorType, .None, kind);
				}
			}
		}
		let other = (id != .None) ? mTarget.GetIntrinsicCostWithLimit(id, scalarType, scope IRType[](scalarType, scalarType), fastMath, .Invalid, kind) :
			mTarget.GetArithmeticInstrCost(mKind.Opcode, scalarType, kind);
		return vectorCost - EvaluateScalarCost(values, other);
	}

	static void GetStrideMask(int start, int stride, int vf, List<int32> mask)
	{
		for (int i < vf)
			mask.Add((.)(start + i * stride));
	}

	// Code

	/// Creates the reduction from the given vector value, scaled with the given factor.
	Value CreateSingleOp(Value vector, int scale, bool isSigned, IRType type)
	{
		Value result;
		if (type.IsFixedVector)
		{
			// Do reduction for each lane.
			// e.g., do reduce add for
			// VL[0] = <4 x Ty> <a, b, c, d>
			// VL[1] = <4 x Ty> <e, f, g, h>
			// Lane[0] = <2 x Ty> <a, e>
			// Lane[1] = <2 x Ty> <b, f>
			// ...
			// result[0] = reduce add Lane[0]
			// result[1] = reduce add Lane[1]
			let lanes = (int)type.NumElements;
			result = PoisonValue.Get(GetWidenedType(vector.mType.ScalarType, lanes));
			for (int i < lanes)
			{
				let mask = scope List<int32>();
				GetStrideMask(i, lanes, GetNumElements(vector.mType) / lanes, mask);
				result = mBuilder.CreateInsertElement(result, EmitReduction(mBuilder.CreateShuffleVector(vector, mask), type), (uint64)i);
			}
		}
		else
			result = EmitReduction(vector, type);
		if (result.mType != type)
			result = mBuilder.CreateIntCast(result, type, isSigned);
		// Improved analysis for add/fadd/xor reductions with same scale factor for all operands of reductions. We can emit scalar ops for them
		// instead.
		return EmitScaleForReusedOps(result, scale);
	}

	/// The vector with the elements of this type instead.
	Value CastElements(Value vector, IRType type, bool isSigned) => (vector.mType.ScalarType == type.ScalarType) ? vector :
		mBuilder.CreateIntCast(vector, GetWidenedType(type, GetNumElements(vector.mType)), isSigned);

	/// Scales the elements of a vector that is not the only one.
	Value ScaleVector(Value original, int scale, bool isSigned, IRType type)
	{
		if (scale <= 1)
			return original;
		var vector = original;
		let scalarType = vector.mType.ScalarType;
		switch (mKind)
		{
		case .Add:
			if (scalarType.IsIntegerOf(1) && (scalarType != type))
			{
				let mask = scope List<int32>();
				for (int i < scale)
				{
					for (int j < GetNumElements(vector.mType))
						mask.Add((.)j);
				}
				return mBuilder.CreateShuffleVector(vector, mask);
			}
			// res = mul vv, n
			vector = CastElements(vector, type, isSigned);
			return mBuilder.CreateMul(vector, GetNumber(vector.mType, scale));
		// res = n % 2 ? 0 : vv
		case .Xor: return (scale % 2 == 0) ? Constant.NullValue(vector.mType) : vector;
		// res = fmul v, n
		case .FAdd: return mBuilder.CreateFMul(vector, GetNumber(vector.mType, scale));
		// res = vv
		default: return vector;
		}
	}

	static Constant GetNumber(IRType type, int value) => type.ScalarType.IsInteger ? type.mContext.GetInt(type, (uint64)value) :
		type.mContext.GetFP(type, .FromValue(type.ScalarType.FloatKind, value));

	/// Splits the values, stored in mVectorValues, into registers/free sub-registers, combines them with the given reduction operation as a vector
	/// operation and then performs single (small enough) reduction.
	Value EmitReduction(IRType type)
	{
		if (mVectorValues.Count == 1)
			return CreateSingleOp(mVectorValues[0].mVector, mVectorValues[0].mScale, mVectorValues[0].mIsSigned, type);
		// Scales each vector and then performs vector combine with the previous value.
		Value result = null;
		bool isResultSigned = false;
		for (let entry in mVectorValues)
		{
			let original = entry.mVector;
			let isSigned = entry.mIsSigned;
			let scalarType = original.mType.ScalarType;
			var vector = ScaleVector(original, entry.mScale, isSigned, type);
			if (result == null)
			{
				result = vector;
				isResultSigned = isSigned;
				continue;
			}
			let isCount = scalarType.IsIntegerOf(1) && (scalarType != type) && result.mType.ScalarType.IsIntegerOf(1);
			if (!isCount)
			{
				result = CastElements(result, type, isResultSigned);
				vector = CastElements(vector, type, isSigned);
			}
			// Ensure that the result is always larger than the vector
			if (GetNumElements(result.mType) < GetNumElements(vector.mType))
				Swap!(result, vector);
			let resultVF = GetNumElements(result.mType), vectorVF = GetNumElements(vector.mType);
			if (isCount)
			{
				// Handle ctpop.
				if (resultVF != vectorVF)
				{
					let resizeMask = scope List<int32>();
					FillMask(resizeMask, resultVF);
					for (int i < vectorVF)
						resizeMask[i] = (.)i;
					vector = mBuilder.CreateShuffleVector(vector, resizeMask);
				}
				let mask = scope List<int32>();
				Iota(mask, resultVF + vectorVF);
				result = mBuilder.CreateShuffleVector(result, vector, mask, "rdx.op");
				continue;
			}
			// extract + op + insert
			if (resultVF == vectorVF)
				result = CreateOp(result, vector, "rdx.op");
			else
			{
				let op = CreateOp(BoUpSLP.CreateExtractVector(mBuilder, result, vectorVF, 0), vector, "rdx.op");
				result = BoUpSLP.CreateInsertVector(mBuilder, result, op, 0);
			}
		}
		return CreateSingleOp(result, 1, false, type);
	}

	/// Emit a horizontal reduction of the vectorized value.
	Value EmitReduction(Value vector, IRType type)
	{
		let scalarType = vector.mType.ElementType;
		if (scalarType.IsIntegerOf(1) && (mKind == .Add) && (type.ScalarType != scalarType))
		{
			// Convert vector_reduce_add(ZExt(<n x i1>)) to ZExtOrTrunc(ctpop(bitcast <n x i1> to in)).
			return mBuilder.CreateUnaryIntrinsic(.Ctpop, mBuilder.CreateBitCast(vector, type.mContext.GetInt((.)vector.mType.NumElements)));
		}
		let id = mKind.ReductionIntrinsic;
		if ((mKind != .FAdd) && (mKind != .FMul))
			return mBuilder.CreateUnaryIntrinsic(id, vector);
		let identity = (mKind == .FMul) ? 1.0 : mBuilder.mFastMath.HasFlag(.NoSignedZeros) ? 0.0 : -0.0;
		let start = type.mContext.GetFP(scalarType, .FromValue(scalarType.FloatKind, identity));
		return mBuilder.CreateIntrinsic(id, scope IRType[](vector.mType), scope Value[](start, vector));
	}

	/// Emits optimized code for unique scalar value reused this many times.
	Value EmitScaleForReusedOps(Value value, int count)
	{
		if (count <= 1)
			return value;
		switch (mKind)
		{
		// res = mul vv, n
		case .Add: return mBuilder.CreateMul(value, GetNumber(value.mType, count));
		// res = n % 2 ? 0 : vv
		case .Xor: return (count % 2 == 0) ? Constant.NullValue(value.mType) : value;
		// res = fmul v, n
		case .FAdd: return mBuilder.CreateFMul(value, GetNumber(value.mType, count));
		// res = vv
		default: return value;
		}
	}

	/// Emits actual operation for the scalar identity values, found during horizontal reduction analysis.
	Value EmitReusedOps(Value original, ValueCounts counts, Dictionary<Value, Value> trackedToOrig)
	{
		let scalars = mR.RootNodeScalars;
		var vector = original;
		if (vector.mType.ElementType != scalars[0].mType)
			vector = mBuilder.CreateIntCast(vector, GetWidenedType(scalars[0].mType, (.)vector.mType.NumElements), mR.IsSignedMinBitwidthRootNode);
		switch (mKind)
		{
		// root = mul prev_root, <1, 1, n, 1>, and the same for fmul
		case .Add, .FAdd:
			let factors = scope List<Constant>();
			for (let value in scalars)
				factors.Add(GetNumber(value.mType, counts[trackedToOrig[value]]));
			let scale = GetConstantVector(factors);
			return (mKind == .Add) ? mBuilder.CreateMul(vector, scale) : mBuilder.CreateFMul(vector, scale);
		// Replace values with even number of repeats with 0, since x xor x = 0.
		// root = shuffle prev_root, zeroinitalizer, <0, 1, 2, vf, 4, vf, 5, 6, 7>, if elements 4th and 6th elements have even number of repeats.
		case .Xor:
			let mask = scope List<int32>();
			Iota(mask, (.)vector.mType.NumElements);
			bool needShuffle = false;
			for (int i < scalars.Count)
			{
				if (counts[trackedToOrig[scalars[i]]] % 2 == 0)
				{
					mask[i] = (.)scalars.Count;
					needShuffle = true;
				}
			}
			return needShuffle ? mBuilder.CreateShuffleVector(vector, Constant.NullValue(vector.mType), mask) : vector;
		// No need for multiple operations with the same value.
		default: return vector;
		}
	}
}
