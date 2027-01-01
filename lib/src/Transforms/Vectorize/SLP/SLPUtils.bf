// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp: options, and questions about lists of values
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

/// The command line options.
struct SLPOptions
{
	public static readonly String[?] cNames = .("slp-revec", "slp-threshold", "slp-skip-early-profitability-check", "slp-vectorize-hor", "slp-vectorize-hor-store",
		"slp-split-alternate-instructions", "slp-max-reg-size", "slp-max-vf", "slp-schedule-budget", "slp-min-reg-size", "slp-recursion-max-depth",
		"slp-min-tree-size", "slp-max-look-ahead-depth", "slp-max-root-look-ahead-depth", "slp-min-strided-loads", "slp-max-stride", "slp-disable-tree-reorder",
		"slp-force-strided-loads", "slp-vectorize-non-power-of-2", "slp-copyable-elements");

	/// Vectors as elements of wider vectors.
	public bool mReVec;
	public int? mCostThreshold;
	public bool mSkipEarlyProfitabilityCheck;
	public bool mVectorizeHor, mStartHorAtStore;
	public bool mSplitAlternateInstructions;
	public int? mMaxVectorRegSize, mMinVectorRegSize, mMaxVF;
	/// Limits the size of scheduling regions in a block. This limit is way higher than needed by real-world functions.
	public int mScheduleRegionSizeBudget;
	public int mRecursionMaxDepth;
	public int mMinTreeSize;
	public int mLookAheadMaxDepth, mRootLookAheadMaxDepth;
	public int mMinProfitableStridedLoads;
	public int mMaxProfitableLoadStride;
	public bool mDisableTreeReorder;
	public bool mForceStridedLoads;
	public bool mVectorizeNonPowerOf2;
	public bool mVectorizeCopyableElements;

	public this(AnalysisManager analyses)
	{
		bool Flag(StringView name, bool defaultValue) => analyses.HasFlag(name) || (analyses.GetOption(name, defaultValue ? 1 : 0) != 0);
		int? Number(StringView name)
		{
			let value = analyses.GetOption(name, int.MinValue);
			return (value == int.MinValue) ? null : value;
		}
		mReVec = Flag("slp-revec", false);
		mCostThreshold = Number("slp-threshold");
		mSkipEarlyProfitabilityCheck = Flag("slp-skip-early-profitability-check", false);
		mVectorizeHor = Flag("slp-vectorize-hor", true);
		mStartHorAtStore = Flag("slp-vectorize-hor-store", false);
		mSplitAlternateInstructions = Flag("slp-split-alternate-instructions", true);
		mMaxVectorRegSize = Number("slp-max-reg-size");
		mMinVectorRegSize = Number("slp-min-reg-size");
		mMaxVF = Number("slp-max-vf");
		mScheduleRegionSizeBudget = analyses.GetOption("slp-schedule-budget", 100000);
		mRecursionMaxDepth = analyses.GetOption("slp-recursion-max-depth", 12);
		mMinTreeSize = analyses.GetOption("slp-min-tree-size", 3);
		mLookAheadMaxDepth = analyses.GetOption("slp-max-look-ahead-depth", 2);
		mRootLookAheadMaxDepth = analyses.GetOption("slp-max-root-look-ahead-depth", 2);
		mMinProfitableStridedLoads = analyses.GetOption("slp-min-strided-loads", 2);
		mMaxProfitableLoadStride = analyses.GetOption("slp-max-stride", 8);
		mDisableTreeReorder = Flag("slp-disable-tree-reorder", false);
		mForceStridedLoads = Flag("slp-force-strided-loads", false);
		mVectorizeNonPowerOf2 = Flag("slp-vectorize-non-power-of-2", false);
		mVectorizeCopyableElements = Flag("slp-copyable-elements", true);
	}

	public int CostThreshold => mCostThreshold ?? 0;
}

/// Specifies the way the mask should be analyzed for undefs/poisonous elements in the shuffle mask.
enum UseMask
{
	/// The mask is a permutation of 1-2 vectors: the elements from the first (mask indices in range [0:VF)).
	FirstArg,
	/// The mask is a permutation of 2 vectors: the elements from the second (mask indices in range [VF:2*VF)).
	SecondArg,
	/// Undef mask elements (-1) are placeholders for future shuffle elements and count as used. Others count as unused, since they're
	/// already marked as used in the mask.
	UndefsAsMask
}

/// What the SLP vectorizer wants to know of values, and how it handles masks.
static class SLPUtils
{
	public const int32 cPoison = -1;
	/// Limit of the number of uses for potentially transformed instructions/values, used in checks to avoid compile-time explode.
	public const int cUsesLimit = 64;

	// Numbers

	public static bool IsPowerOf2(int value) => (value > 0) && ((value & (value - 1)) == 0);
	public static int DivideCeil(int a, int b) => (a + b - 1) / b;
	public static int BitFloor(int value) => (value == 0) ? 0 : 1 << MathExtras.Log2((uint64)value);
	public static int BitCeil(int value) => (value <= 1) ? 1 : 1 << (MathExtras.Log2((uint64)(value - 1)) + 1);

	/// Returns power-of-2 number of elements in a single register (part), given the total number of elements and number of registers.
	public static int GetPartNumElems(int size, int numParts) => Math.Min(size, BitCeil(DivideCeil(size, numParts)));

	/// The number of elements that remain for a part, given the number in a full one.
	public static int GetNumElems(int size, int partNumElems, int part) => Math.Min(partNumElems, size - part * partNumElems);

	// Types

	/// The type of the stored value for stores, of the operands for compares and of the inserted element for insertelement. Otherwise, just
	/// the type of the value.
	public static IRType GetValueType(Value value)
	{
		if (let inst = value as Instruction)
		{
			switch (inst.mOpcode)
			{
			case .Store, .ICmp, .FCmp: return inst.GetOperand(0).mType;
			case .InsertElement: return inst.GetOperand(1).mType;
			default:
			}
		}
		return value.mType;
	}

	public static int GetNumElements(IRType type) => type.IsFixedVector ? (int)type.NumElements : 1;

	/// The vector of VF scalars, which may be vectors themselves.
	public static IRType GetWidenedType(IRType scalarType, int vf) => scalarType.mContext.GetVector(scalarType.ScalarType, (.)(vf * GetNumElements(scalarType)));

	/// A fixed vector with these elements.
	public static Constant GetConstantVector(List<Constant> elements)
	{
		let type = elements[0].mType;
		return type.mContext.GetAggregate(type.mContext.GetVector(type, (.)elements.Count), elements);
	}

	// Kinds of values

	/// Constants, but not globals or constant expressions.
	public static bool IsConstant(Value value) => (value is Constant) && !(value is ConstantExpr) && !(value is GlobalValue);

	public static Opcode OpcodeOf(Value value) => ((Instruction)value).mOpcode;
	public static bool IsOpcode(Value value, Opcode opcode)
	{
		let inst = value as Instruction;
		return (inst != null) && (inst.mOpcode == opcode);
	}
	public static bool IsPoison(Value value) => value is PoisonValue;
	public static bool IsUndef(Value value) => value is UndefValue;
	public static bool IsPhi(Value value) => value is PHINode;

	public static bool IsVectorLike(Value value)
	{
		if (value is UndefValue)
			return true;
		let inst = value as Instruction;
		return (inst != null) && ((inst.mOpcode == .InsertElement) || (inst.mOpcode == .ExtractElement) || (inst.mOpcode == .ExtractValue));
	}

	/// Undef, insertelement/extractelement with constant indices for fixed vector type or extractvalue.
	public static bool IsVectorLikeInstWithConstOps(Value value)
	{
		if (!IsVectorLike(value))
			return false;
		let inst = value as Instruction;
		if ((inst == null) || (inst.mOpcode == .ExtractValue))
			return true;
		if (!inst.GetOperand(0).mType.IsFixedVector)
			return false;
		return IsConstant(inst.GetOperand((inst.mOpcode == .ExtractElement) ? 1 : 2));
	}

	/// Not an intrinsic for everything but calls of one.
	public static IntrinsicID IntrinsicOf(Value value) => (value is CallBase) ? ((CallBase)value).IntrinsicID : .None;

	public static mixin ClearWithValues(var dictionary)
	{
		for (let value in dictionary.Values)
			delete value;
		dictionary.Clear();
	}

	// Lists of values

	public static bool All(Span<Value> values, function bool(Value) test)
	{
		for (let value in values)
		{
			if (!test(value))
				return false;
		}
		return true;
	}

	public static bool Any(Span<Value> values, function bool(Value) test)
	{
		for (let value in values)
		{
			if (test(value))
				return true;
		}
		return false;
	}

	public static int CountOf(Span<Value> values, function bool(Value) test)
	{
		int count = 0;
		for (let value in values)
		{
			if (test(value))
				count++;
		}
		return count;
	}

	public static bool AllOfOpcode(Span<Value> values, Opcode opcode)
	{
		for (let value in values)
		{
			if (!IsOpcode(value, opcode))
				return false;
		}
		return true;
	}

	public static bool AnyOfOpcode(Span<Value> values, Opcode opcode)
	{
		for (let value in values)
		{
			if (IsOpcode(value, opcode))
				return true;
		}
		return false;
	}

	public static Instruction FirstInstruction(Span<Value> values)
	{
		for (let value in values)
		{
			if (let inst = value as Instruction)
				return inst;
		}
		return null;
	}

	public static bool SameValues(Span<Value> a, Span<Value> b)
	{
		if (a.Length != b.Length)
			return false;
		for (int i < a.Length)
		{
			if (a[i] != b[i])
				return false;
		}
		return true;
	}

	/// A number for a list of values, in place of the hash of their addresses.
	public static int HashValues(Span<Value> values)
	{
		int hash = values.Length;
		for (let value in values)
			hash = (hash &* 0x100000001B3) ^ (int)Internal.UnsafeCastToPtr(value);
		return hash;
	}

	public static bool AllSameBlock(Span<Value> values)
	{
		let first = FirstInstruction(values);
		if (first == null)
			return false;
		if (All(values, => IsVectorLikeInstWithConstOps))
			return true;
		bool isBefore = true;
		for (let value in values)
		{
			isBefore &= value != first;
			if (isBefore || (value is PoisonValue))
				continue;
			let inst = value as Instruction;
			if ((inst == null) || (inst.mParent != first.mParent))
				return false;
		}
		return true;
	}

	/// Constant expressions and globals can't be vectorized like normal integer/FP constants.
	public static bool AllConstant(Span<Value> values) => All(values, => IsConstant);

	/// All of the values are identical or undef.
	public static bool IsSplat(Span<Value> values)
	{
		Value first = null;
		for (let value in values)
		{
			if (value is UndefValue)
				continue;
			if (first == null)
				first = value;
			else if (value != first)
				return false;
		}
		return first != null;
	}

	public static bool AllSameType(Span<Value> values)
	{
		for (let value in values)
		{
			if (value.mType != values[0].mType)
				return false;
		}
		return true;
	}

	/// All instructions have the same opcode, and compares the same predicate. Poison fits everywhere.
	public static bool AllSameOpcode(Span<Value> values)
	{
		let main = FirstInstruction(values);
		if (main == null)
			return true;
		let mainCompare = main as CmpInst;
		bool isBefore = true;
		for (let value in values)
		{
			isBefore &= value != main;
			if (isBefore)
				continue;
			if (let compare = value as CmpInst)
			{
				if ((mainCompare == null) || (mainCompare.mPredicate != compare.mPredicate))
					return false;
			}
			else if (let inst = value as Instruction)
			{
				if (inst.mOpcode != main.mOpcode)
					return false;
			}
			else if (!(value is PoisonValue))
				return false;
		}
		return true;
	}

	// Commutative instructions

	/// Whether the operands may change places. Differences are commutative if all uses ignore the sign: equality comparisons with zero and
	/// absolute values. The uses are those of valWithUses, which differs from inst if that stands for an interchangeable instruction.
	public static bool IsCommutative(Instruction inst, Value valWithUses, bool isCopyable = false)
	{
		if (let compare = inst as CmpInst)
		{
			let predicate = compare.mPredicate;
			return predicate.IsInt ? predicate.IsEquality : predicate.IsFPEquality || (predicate == .FFalse) || (predicate == .FTrue) || (predicate == .ORD) ||
				(predicate == .UNO);
		}
		if (inst.IsBinaryOp)
		{
			if (inst.mOpcode.IsCommutative)
				return true;
			if ((inst.mOpcode != .Sub) && (inst.mOpcode != .FSub))
				return false;
			if (!valWithUses.TracksUses || valWithUses.HasNUsesOrMore(cUsesLimit))
				return false;
			for (let use in valWithUses.Uses)
			{
				let user = use.mUser;
				if (inst.mOpcode == .FSub)
				{
					if ((user.IntrinsicID == .Fabs) && (user.GetOperand(0) == valWithUses))
						continue;
					return false;
				}
				if (let compare = user as CmpInst)
				{
					if (compare.mPredicate.IsEquality && (compare.GetOperand(0) == valWithUses) && Match(compare.GetOperand(1), m_Zero()))
						continue;
					return false;
				}
				// Commutative, if abs(sub nsw, true) or abs(sub, false).
				if ((user.IntrinsicID != .Abs) || (user.GetOperand(0) != valWithUses))
					return false;
				let flag = user.GetOperand(1) as ConstantInt;
				let used = InstCast.AsBinaryOperator(valWithUses);
				if ((flag == null) || !((!isCopyable && (used != null) && !used.HasNoSignedWrap) || flag.mValue.IsOne))
					return false;
			}
			return true;
		}
		return inst.IsCommutative;
	}

	public static bool IsCommutative(Instruction inst) => IsCommutative(inst, inst);

	/// In commutative operations, not all operands might be commutable, e.g. for fmuladd only the first two are.
	public static bool IsCommutableOperand(Instruction inst, int operand)
	{
		if ((inst is CmpInst) || (inst.mOpcode == .Sub) || (inst.mOpcode == .FSub))
			return true;
		if (inst.IntrinsicID != .None)
			return inst.IsCommutative && (operand < 2);
		return inst.mOpcode.IsCommutative;
	}

	/// The blocks of a phi are no operands for upstream.
	public static int OperandCountOf(Instruction inst) => (inst is PHINode) ? ((PHINode)inst).NumIncoming : inst.NumOperands;
	public static Value OperandOf(Instruction inst, int index) => (inst is PHINode) ? ((PHINode)inst).GetIncomingValue(index) : inst.GetOperand(index);

	/// The number of operands. Only the first two of a commutative intrinsic count.
	public static int GetNumberOfPotentiallyCommutativeOps(Instruction inst) => ((inst.IntrinsicID != .None) && IsCommutative(inst)) ? 2 : inst.NumOperands;

	public static bool IsValidForAlternation(Opcode opcode) => !opcode.IsIntDivRem;

	/// The order of upstream's Value::getValueID.
	public static int ValueIDOf(Value value)
	{
		if (let inst = value as Instruction)
			return 100 + (int)inst.mOpcode;
		switch (value.GetType())
		{
		case typeof(UndefValue): return 0;
		case typeof(PoisonValue): return 1;
		case typeof(ConstantAggregateZero): return 2;
		case typeof(ConstantString): return 3;
		case typeof(ConstantInt): return 5;
		case typeof(ConstantFP): return 6;
		case typeof(ConstantPointerNull): return 8;
		case typeof(ConstantTokenNone): return 9;
		case typeof(ConstantAggregate), typeof(ConstantSplat):
			let element = ((User)value).GetOperand(0);
			let isData = (element is ConstantInt) || (element is ConstantFP);
			return isData ? (value.mType.IsVector ? 4 : 3) : value.mType.IsArray ? 10 : value.mType.IsStruct ? 11 : 12;
		case typeof(GlobalVariable): return 16;
		case typeof(BlockAddress): return 17;
		case typeof(ConstantExpr): return 18;
		case typeof(GlobalWrapper): return 19;
		case typeof(ConstantPtrAuth): return 21;
		case typeof(Argument): return 30;
		default: return (value is IRFunction) ? 13 : (value is GlobalValue) ? 14 : 40;
		}
	}

	// Positions in aggregates

	/// The index of an insertelement or insertvalue, where nested aggregates count as flat. Offset is the base for the index.
	public static int? GetElementIndex(Value value, int offset = 0)
	{
		let inst = value as Instruction;
		if (inst == null)
			return null;
		if (inst.mOpcode == .InsertElement)
		{
			let type = inst.mType;
			let index = inst.GetOperand(2) as ConstantInt;
			if (!type.IsFixedVector || (index == null) || index.mValue.UGe(type.NumElements))
				return null;
			return offset * (int)type.NumElements + (int)index.ZExtValue;
		}
		if (inst.mOpcode != .InsertValue)
			return null;
		int index = offset;
		var type = inst.mType;
		for (let position in ((ValueIndexInst)inst).mIndices)
		{
			if (type.IsStruct)
			{
				index *= type.mContained.Count;
				type = type.mContained[(int)position];
			}
			else if (type.IsArray)
			{
				index *= (int)type.NumElements;
				type = type.ElementType;
			}
			else
				return null;
			index += (int)position;
		}
		return index;
	}

	/// The index of an extractelement or extractvalue.
	public static int? GetExtractIndex(Instruction extract)
	{
		if (extract.mOpcode == .ExtractElement)
		{
			let index = extract.GetOperand(1) as ConstantInt;
			return (index == null) ? null : (int)index.mValue.LimitedValue();
		}
		let indices = ((ValueIndexInst)extract).mIndices;
		return (indices.Count != 1) ? null : (int)indices[0];
	}

	// Undefined elements

	/// Prepares a use bitset for the given mask either for the first argument or for the second.
	public static void BuildUseMask(int vf, Span<int32> mask, UseMask argument, BitVector result)
	{
		result.Resize(vf);
		result.AddAll();
		for (int i < mask.Length)
		{
			let element = mask[i];
			if (element == cPoison)
			{
				if (argument == .UndefsAsMask)
					result.Remove(i);
				continue;
			}
			if ((argument == .FirstArg) && (element < vf))
				result.Remove(element);
			else if ((argument == .SecondArg) && (element >= vf))
				result.Remove(element - vf);
		}
	}

	static bool IsUndefOrPoison(Value value, bool poisonOnly) => poisonOnly ? (value is PoisonValue) : (value is UndefValue);

	/// Checks if the given value is actually an undefined constant vector. If there is a mask of uses, also tries to check if the non-masked
	/// elements actually mask the insertelement buildvector, if any. The result has one bit without a mask.
	public static void GetUndefVector(Value vector, BitVector result, BitVector useMask = null, bool poisonOnly = false)
	{
		let hasMask = (useMask != null) && (useMask.Count != 0);
		result.Clear();
		result.Resize(hasMask ? useMask.Count : 1);
		result.AddAll();
		if (IsUndefOrPoison(vector, poisonOnly))
			return;
		if (!vector.mType.IsFixedVector)
		{
			result.Clear();
			return;
		}
		if (let constant = vector as Constant)
		{
			for (int i < (int)vector.mType.NumElements)
			{
				let element = constant.GetAggregateElement(i);
				if ((element != null) && !IsUndefOrPoison(element, poisonOnly) && (!hasMask || ((i < useMask.Count) && !useMask[i])))
					result.Remove(i);
			}
			return;
		}
		if (!hasMask)
		{
			result.Clear();
			return;
		}
		Value source = vector;
		while (IsOpcode(source, .InsertElement))
		{
			let insert = (Instruction)source;
			source = insert.GetOperand(0);
			if (IsUndefOrPoison(insert.GetOperand(1), poisonOnly))
				continue;
			let index = GetElementIndex(insert);
			if (index == null)
			{
				result.Clear();
				return;
			}
			if ((index.Value < useMask.Count) && !useMask[index.Value])
				result.Remove(index.Value);
		}
		// TODO: Add analysis for shuffles here too.
		if (vector == source)
			result.Clear();
		else
		{
			let inner = scope BitVector();
			GetUndefVector(source, inner, scope BitVector(useMask.Count), poisonOnly);
			result.Intersect(inner);
		}
	}

	public static bool IsUndefVector(Value vector, BitVector useMask = null, bool poisonOnly = false)
	{
		let bits = scope BitVector();
		GetUndefVector(vector, bits, useMask, poisonOnly);
		return bits.IsFull;
	}

	/// Checks if the vector of instructions can be represented as a shuffle, like:
	/// %x0 = extractelement <4 x i8> %x, i32 0
	/// %x3 = extractelement <4 x i8> %x, i32 3
	/// %y1 = extractelement <4 x i8> %y, i32 1
	/// %y2 = extractelement <4 x i8> %y, i32 2
	/// which is shufflevector %x, %y, <0, 3, 5, 6>. The mask will be equivalent to the extracted elements.
	public static ShuffleKind? IsFixedVectorShuffle(Span<Value> values, List<int32> mask, AssumptionCache assumptions)
	{
		if (!AnyOfOpcode(values, .ExtractElement))
			return null;
		int size = 0;
		bool hasNonUndefVector = false;
		for (let value in values)
		{
			if (!IsOpcode(value, .ExtractElement))
				continue;
			let vector = ((Instruction)value).GetOperand(0);
			if (vector.mType.IsFixedVector)
				size = Math.Max(size, (int)vector.mType.NumElements);
			if (!hasNonUndefVector && !(vector is UndefValue))
				hasNonUndefVector = ValueTracking.IsGuaranteedNotToBePoison(vector, assumptions);
		}
		Value vector1 = null, vector2 = null;
		bool isSelect = false, isPermute = false;
		mask.Clear();
		mask.AddRepeated(values.Length, cPoison);
		for (int i < values.Length)
		{
			// Undef can be represented as an undef element in a vector.
			if (values[i] is UndefValue)
				continue;
			let extract = (Instruction)values[i];
			let vector = extract.GetOperand(0);
			if (vector.mType.IsScalableVector)
				return null;
			// We can extractelement from undef or poison vector.
			if (IsUndefVector(vector, null, true))
				continue;
			// All vector operands must have the same number of vector elements.
			if (vector is UndefValue)
				mask[i] = (.)i;
			else
			{
				if (extract.GetOperand(1) is UndefValue)
					continue;
				let index = extract.GetOperand(1) as ConstantInt;
				if (index == null)
					return null;
				// Undefined behavior if the index is negative or >= size.
				if (index.mValue.UGe((uint64)size))
					continue;
				mask[i] = (.)index.ZExtValue;
			}
			if (hasNonUndefVector && IsUndefVector(vector))
				continue;
			// For correct shuffling we have to have at most 2 different vector operands in all extractelement instructions.
			if ((vector1 == null) || (vector1 == vector))
				vector1 = vector;
			else if ((vector2 == null) || (vector2 == vector))
			{
				vector2 = vector;
				mask[i] += (.)size;
			}
			else
				return null;
			if (isPermute)
				continue;
			// If the extract index is not the same as the operation number, it is a permutation.
			if (mask[i] % size != i)
			{
				isPermute = true;
				isSelect = false;
				continue;
			}
			isSelect = true;
		}
		// If we're not crossing lanes in different vectors, consider it as blending.
		if (isSelect && (vector2 != null))
			return .Select;
		// If the second was never used, we have a permutation of a single vector, otherwise we have permutation of 2 vectors.
		return (vector2 != null) ? .PermuteTwoSrc : .PermuteSingleSrc;
	}

	// Shuffles of subvectors

	/// Masks for elements become masks for the scalars in them, if the elements are vectors.
	public static void TransformScalarShuffleIndicesToVector(int numElements, List<int32> mask)
	{
		let old = scope List<int32>();
		old.AddRange(mask);
		mask.Clear();
		for (let element in old)
		{
			for (int j < numElements)
				mask.Add((element == cPoison) ? cPoison : (.)(element * numElements + j));
		}
	}

	/// The number of groups of shufflevector. In a group all extract a subvector from the same source, and together they use all its elements.
	/// 0 if the values are no such groups.
	public static int GetShufflevectorNumGroups(Span<Value> values)
	{
		if (values.IsEmpty || !AllOfOpcode(values, .ShuffleVector))
			return 0;
		let first = (ShuffleVectorInst)values[0];
		let sourceCount = (int)first.GetOperand(0).mType.NumElements;
		let maskSize = first.mMask.Count;
		if (sourceCount % maskSize != 0)
			return 0;
		let groupSize = sourceCount / maskSize;
		if ((groupSize == 0) || (values.Length % groupSize != 0))
			return 0;
		int groups = 0;
		for (int i = 0; i < values.Length; i += groupSize)
		{
			let source = ((ShuffleVectorInst)values[i]).GetOperand(0);
			let expected = scope BitVector(groupSize);
			for (let value in values.Slice(i, groupSize))
			{
				let shuffle = (ShuffleVectorInst)value;
				if (shuffle.GetOperand(0) != source)
					return 0;
				int index = 0;
				if (!ShuffleVectorInst.IsExtractSubvectorMask(shuffle.mMask, (int)source.mType.NumElements, ref index))
					return 0;
				expected.Add(index / maskSize);
			}
			if (!expected.IsFull)
				return 0;
			groups++;
		}
		return groups;
	}

	/// The mask to vectorize shufflevectors, as if their sources were one vector.
	public static void CalculateShufflevectorMask(Span<Value> values, List<int32> mask)
	{
		let sourceCount = (int)((ShuffleVectorInst)values[0]).GetOperand(0).mType.NumElements;
		int length = 0;
		for (let value in values)
		{
			for (let element in ((ShuffleVectorInst)value).mMask)
				mask.Add((element == cPoison) ? cPoison : (.)(length + element));
			length += sourceCount;
		}
	}

	// Masks and orders

	public static void FillMask(List<int32> mask, int count, int32 value = cPoison)
	{
		mask.Clear();
		mask.AddRepeated(count, value);
	}

	public static void Iota(List<int32> mask, int count, int start = 0)
	{
		mask.Clear();
		for (int i < count)
			mask.Add((.)(start + i));
	}

	public static void Assign(List<int32> list, Span<int32> values)
	{
		list.Clear();
		for (let value in values)
			list.Add(value);
	}

	public static void Assign(List<Value> list, Span<Value> values)
	{
		list.Clear();
		for (let value in values)
			list.Add(value);
	}

	public static bool SameMask(Span<int32> a, Span<int32> b)
	{
		if (a.Length != b.Length)
			return false;
		for (int i < a.Length)
		{
			if (a[i] != b[i])
				return false;
		}
		return true;
	}

	/// Each part of the mask with VF elements is all poison or uses every element of one vector.
	public static bool IsOneUseSingleSourceMask(Span<int32> mask, int vf)
	{
		if ((vf <= 0) || (mask.Length < vf) || (mask.Length % vf != 0))
			return false;
		for (int start = 0; start < mask.Length; start += vf)
		{
			let part = mask.Slice(start, vf);
			if (IsAllPoison(part))
				continue;
			let used = scope BitVector(vf);
			for (let index in part)
			{
				if ((index != cPoison) && (index < vf))
					used.Add(index);
			}
			if (!used.IsFull)
				return false;
		}
		return true;
	}

	public static bool IsAllPoison(Span<int32> mask)
	{
		for (let element in mask)
		{
			if (element != cPoison)
				return false;
		}
		return true;
	}

	/// Shuffles the mask in accordance with the sub mask. Extending many inputs supports reshuffling of the mask with two input vectors.
	public static void AddMask(List<int32> mask, Span<int32> subMask, bool extendingManyInputs = false)
	{
		if (subMask.IsEmpty)
			return;
		if (mask.IsEmpty)
		{
			for (let element in subMask)
				mask.Add(element);
			return;
		}
		let result = scope List<int32>();
		let limit = Math.Min(mask.Count, subMask.Length);
		for (let element in subMask)
		{
			if ((element == cPoison) || (!extendingManyInputs && ((element >= limit) || (mask[element] >= limit))))
				result.Add(cPoison);
			else
				result.Add(mask[element]);
		}
		Assign(mask, result);
	}

	/// Order may have elements assigned special value (size) which is out of bounds. Such indices only appear on places which correspond to
	/// undef values (see CanReuseExtract for details) and used in order to avoid undef values have effect on operands ordering.
	/// This gives the unused indices to them, e.g. 6 9 5 4 9 2 1 0 becomes 6 3 5 4 7 2 1 0.
	public static void FixupOrderingIndices(List<int32> order)
	{
		let unused = scope BitVector(order.Count);
		unused.AddAll();
		for (let index in order)
		{
			if (index < order.Count)
				unused.Remove(index);
		}
		int next = unused.First;
		for (var index in ref order)
		{
			if (index < order.Count)
				continue;
			index = (.)next;
			next = unused.Next(next + 1);
		}
	}

	/// An identity order should be represented as an empty order, so this is used to decide if we can canonicalize a computed order. Undef
	/// elements (represented as size) are ignored.
	public static bool IsIdentityOrder(Span<int32> order)
	{
		for (int i < order.Length)
		{
			if ((order[i] != i) && (order[i] != order.Length))
				return false;
		}
		return true;
	}

	/// The list of a key, which is created when it is missing.
	public static List<TValue> ListOf<TKey, TValue>(Dictionary<TKey, List<TValue>> map, TKey key) where TKey : IHashable
	{
		if (!map.TryGetValue(key, var list))
			map[key] = list = new .();
		return list;
	}

	/// Transforms the mask for scalars that are reused according to the other mask.
	public static void ReorderReuses(List<int32> reuses, Span<int32> mask)
	{
		let previous = scope List<int32>();
		Assign(previous, reuses);
		for (int i < previous.Count)
		{
			if (mask[i] != cPoison)
				reuses[mask[i]] = previous[i];
		}
	}

	/// Transforms the order of the scalars in accordance with the given mask. If the result is just an identity order, it is cleared.
	public static void ReorderOrder(List<int32> order, Span<int32> mask, bool bottomOrder = false)
	{
		let count = mask.Length;
		if (bottomOrder)
		{
			let previous = scope List<int32>();
			if (order.IsEmpty)
				Iota(previous, count);
			else
				Assign(previous, order);
			FillMask(order, count, (.)count);
			for (int i < count)
			{
				if (mask[i] != cPoison)
					order[i] = previous[mask[i]];
			}
			if (IsIdentityOrder(order))
			{
				order.Clear();
				return;
			}
			FixupOrderingIndices(order);
			return;
		}
		let maskOrder = scope List<int32>();
		if (order.IsEmpty)
			Iota(maskOrder, count);
		else
			InversePermutation(order, maskOrder);
		ReorderReuses(maskOrder, mask);
		if (ShuffleVectorInst.IsIdentityMask(maskOrder, count))
		{
			order.Clear();
			return;
		}
		FillMask(order, count, (.)count);
		for (int i < count)
		{
			if (maskOrder[i] != cPoison)
				order[maskOrder[i]] = (.)i;
		}
		FixupOrderingIndices(order);
	}

	public static void InversePermutation(Span<int32> indices, List<int32> mask)
	{
		FillMask(mask, indices.Length);
		for (int i < indices.Length)
			mask[indices[i]] = (.)i;
	}

	/// Reorders the list of scalars in accordance with the given mask.
	public static void ReorderScalars(List<Value> scalars, Span<int32> mask)
	{
		let previous = scope List<Value>();
		previous.AddRange(scalars);
		let poison = PoisonValue.Get(scalars[0].mType);
		for (var scalar in ref scalars)
			scalar = poison;
		for (int i < previous.Count)
		{
			if (mask[i] != cPoison)
				scalars[mask[i]] = previous[i];
		}
	}

	/// Selects opcodes: false for the first and true for the second.
	public static void GetAltInstrMask(Span<Value> values, IRType scalarType, Opcode opcode1, BitVector result)
	{
		let count = GetNumElements(scalarType);
		result.Resize(values.Length * count);
		for (int lane < values.Length)
		{
			if ((values[lane] is PoisonValue) || (OpcodeOf(values[lane]) != opcode1))
				continue;
			for (int i < count)
				result.Add(lane * count + i);
		}
	}

	// Scheduling

	/// The value is no instruction or one that does not read/write memory and all operands are either not instructions or phi nodes or
	/// instructions from different blocks.
	public static bool AreAllOperandsNonInsts(Value value)
	{
		let inst = value as Instruction;
		if (inst == null)
			return true;
		if (ValueTracking.MayHaveNonDefUseDependency(inst))
			return false;
		for (let operand in inst.Operands)
		{
			let source = operand as Instruction;
			if ((source != null) && !(source is PHINode) && (source.mParent == inst.mParent))
				return false;
		}
		return true;
	}

	/// The value is no instruction or one that does not read/write memory and all users are phi nodes or instructions from different blocks.
	public static bool IsUsedOutsideBlock(Value value)
	{
		let inst = value as Instruction;
		if (inst == null)
			return true;
		// Limits the number of uses to save compile time.
		if (inst.MayReadOrWriteMemory || inst.HasNUsesOrMore(cUsesLimit))
			return false;
		for (let user in inst.Users)
		{
			let userInst = user as Instruction;
			if ((userInst != null) && (userInst.mParent == inst.mParent) && !(userInst is PHINode))
				return false;
		}
		return true;
	}

	/// All operands and all users do not need to be scheduled in the current basic block.
	public static bool DoesNotNeedToBeScheduled(Value value) => AreAllOperandsNonInsts(value) && IsUsedOutsideBlock(value);

	/// It is so if all either instructions have operands that do not require scheduling or their users do not require scheduling since they are
	/// phis or in other basic blocks.
	public static bool DoesNotNeedToSchedule(Span<Value> values) =>
		!values.IsEmpty && (All(values, => IsUsedOutsideBlock) || All(values, => AreAllOperandsNonInsts));

	/// The location that a load or store accesses.
	public static MemoryLocation GetLocation(Instruction inst) => ((inst.mOpcode == .Load) || (inst.mOpcode == .Store)) ? MemoryLocation.Get(inst) : .Unknown;

	/// The instruction is not a volatile or atomic load/store.
	public static bool IsSimple(Instruction inst)
	{
		if ((inst.mOpcode == .Load) || (inst.mOpcode == .Store))
			return inst.IsSimple;
		if (let call = InstCast.AsCallInst(inst))
		{
			if (call.IsMemSet || call.IsMemTransfer)
				return !call.IsVolatileMemIntrinsic;
		}
		return true;
	}
}

/// Questions that depend on the target and the options.
class SLPBase
{
	protected SLPOptions mOptions;
	protected TargetTransformInfo mTarget;
	protected TargetLibraryInfo mLibrary;
	protected AssumptionCache mAssumptions;
	protected DataLayout mLayout;
	protected AnalysisManager mAnalyses;

	protected this(SLPBase other)
	{
		mOptions = other.mOptions;
		mTarget = other.mTarget;
		mLibrary = other.mLibrary;
		mAssumptions = other.mAssumptions;
		mLayout = other.mLayout;
		mAnalyses = other.mAnalyses;
	}

	protected this(IRFunction func, AnalysisManager analyses)
	{
		mOptions = .(analyses);
		mTarget = analyses.Get<TargetTransformInfo>(func);
		mLibrary = analyses.Get<TargetLibraryInfo>(func);
		mAssumptions = analyses.Get<AssumptionCache>(func);
		mLayout = func.mModule.mDataLayout;
		mAnalyses = analyses;
	}

	/// The most important thing to filter here are types which are invalid in LLVM vectors. We also filter target specific types which have
	/// absolutely no meaningful vectorization path such as x86_fp80 and ppc_f128.
	public bool IsValidElementType(IRType type)
	{
		// TODO: Support ScalableVectorType.
		let element = (mOptions.mReVec && type.IsFixedVector) ? type.ScalarType : type;
		return (element.IsInteger || element.IsFloatingPoint || element.IsPointer || element.CanBeVectorElement) && (element.mKind != .X86FP80) &&
			(element.mKind != .PPCFP128);
	}

	/// The number of elements, not less than the size, which forms a type that legalization splits into whole vectors.
	public int GetFullVectorNumberOfElements(IRType type, int size)
	{
		if (!IsValidElementType(type))
			return BitCeil(size);
		let parts = mTarget.GetNumberOfParts(GetWidenedType(type, size));
		if ((parts == 0) || (parts >= size))
			return BitCeil(size);
		return BitCeil(DivideCeil(size, parts)) * parts;
	}

	/// The number of elements, not greater than the size, which forms a type that legalization splits into whole vectors.
	public int GetFloorFullVectorNumberOfElements(IRType type, int size)
	{
		if (!IsValidElementType(type))
			return BitFloor(size);
		let parts = mTarget.GetNumberOfParts(GetWidenedType(type, size));
		if ((parts == 0) || (parts >= size))
			return BitFloor(size);
		let registerVF = BitCeil(DivideCeil(size, parts));
		return (registerVF > size) ? BitFloor(size) : (size / registerVF) * registerVF;
	}

	/// The widened type is a full vector, i.e. adding extra element results in extra parts upon type legalization.
	public bool HasFullVectorsOrPowerOf2(IRType type, int size)
	{
		if (size <= 1)
			return false;
		if (!IsValidElementType(type) && !type.IsFixedVector)
			return false;
		if (IsPowerOf2(size))
			return true;
		let parts = mTarget.GetNumberOfParts(GetWidenedType(type, size));
		return (parts > 0) && (parts < size) && IsPowerOf2(size / parts) && (size % parts == 0);
	}

	/// The number of parts the type will be split into at the codegen phase. If the type is going to be scalarized or does not use whole
	/// registers, returns 1.
	public int GetNumberOfParts(IRType vectorType, int limit = int.MaxValue)
	{
		let parts = mTarget.GetNumberOfParts(vectorType);
		if ((parts == 0) || (parts >= limit))
			return 1;
		let size = GetNumElements(vectorType);
		if ((parts >= size) || (size % parts != 0) || !HasFullVectorsOrPowerOf2(vectorType.ElementType, size / parts))
			return 1;
		return parts;
	}

	/// The scalar is an operand of the instruction that stays scalar in the vector form.
	public bool DoesInTreeUserNeedToExtract(Value scalar, Instruction user)
	{
		if (user == null)
			return false;
		switch (user.mOpcode)
		{
		case .Load, .Store:
			return ((MemoryInst)user).Pointer == scalar;
		case .Call:
			let call = (CallBase)user;
			let id = VectorUtils.GetVectorIntrinsicIDForCall(call, mLibrary);
			for (int i < call.mNumArgs)
			{
				if ((call.GetOperand(i) == scalar) && VectorUtils.IsVectorIntrinsicWithScalarOpAtArg(id, i))
					return true;
			}
			return false;
		default:
			return false;
		}
	}

	protected void Unsupported(StringView what) => mAnalyses.ReportUnsupported(scope $"slp-vectorizer: {what}");
}
