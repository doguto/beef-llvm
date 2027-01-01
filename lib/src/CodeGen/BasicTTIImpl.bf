// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the costs in llvm/include/llvm/CodeGen/BasicTTIImpl.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// What an intrinsic costs depends on.
class IntrinsicCostInfo
{
	/// Without the suffix for the types
	public StringView mName;
	public IRType mType;
	/// Missing if only the types are known
	public Span<Value> mArguments;
	public Span<IRType> mTypes;
	public InstFlags mFlags;
	public CallBase mCall;
	/// Of the arguments and the result, if that is known already
	public InstructionCost? mScalarizationCost;

	public this(StringView name, IRType type, Span<IRType> types, InstFlags flags = default)
	{
		mName = name;
		mType = type;
		mTypes = types;
		mFlags = flags;
	}

	public bool IsTypeBased => mArguments.IsEmpty;
}

/// Costs that follow from what instruction selection does with operations and types. Targets have tables for the rest.
abstract class BasicTTIImpl : TargetTransformInfo
{
	protected this(DataLayout layout, AnalysisManager analyses) : base(layout, analyses)
	{
	}

	protected abstract TargetLowering Lowering { get; }
	/// The legal type that a type ends up as, and in how many parts.
	protected abstract (int cost, EVT type) GetLegalizationCost(EVT type);

	protected EVT TypeOf(IRType type) => EVT.Of(type, mLayout);
	protected (int cost, EVT type) GetLegalizationCost(IRType type) => GetLegalizationCost(TypeOf(type));

	protected static IRType FixedVector(IRType element, int count) => element.mContext.GetVector(element, (uint64)count, false);
	protected static int CountOf(IRType vector) => (int)vector.NumElements;

	// Parts of vectors

	/// Takes apart or puts together all of a vector.
	protected InstructionCost ScalarizationOverhead(IRType type, bool isInsert, bool isExtract, TargetCostKind kind) =>
		type.IsScalableVector ? .Invalid : GetScalarizationOverhead(type, APInt.AllOnes(CountOf(type)), isInsert, isExtract, kind);

	public override InstructionCost GetScalarizationOverhead(IRType type, APInt demandedElements, bool isInsert, bool isExtract, TargetCostKind kind)
	{
		if (type.IsScalableVector)
			return .Invalid;
		InstructionCost cost = 0;
		for (int i < CountOf(type))
		{
			if (!demandedElements[i])
				continue;
			if (isInsert)
				cost += GetVectorInstrCost(.InsertElement, type, kind, i);
			if (isExtract)
				cost += GetVectorInstrCost(.ExtractElement, type, kind, i);
		}
		return cost;
	}

	protected InstructionCost OperandsScalarizationOverhead(Span<IRType> types, TargetCostKind kind)
	{
		InstructionCost cost = 0;
		for (let type in types)
		{
			if (type.IsVector)
				cost += ScalarizationOverhead(type, false, true, kind);
		}
		return cost;
	}

	/// The types of the arguments that are not constants, each argument once.
	protected static void FilterOperands(Span<Value> arguments, Span<IRType> types, List<IRType> result)
	{
		let seen = scope HashSet<Value>();
		for (int i < arguments.Length)
		{
			if (!(arguments[i] is Constant) && seen.Add(arguments[i]))
				result.Add(types[i]);
		}
	}

	/// Of an instruction on vectors of one type. Without operands the cost is that of one.
	InstructionCost ScalarizationOverhead(IRType type, Span<Value> operands, TargetCostKind kind)
	{
		let cost = ScalarizationOverhead(type, true, false, kind);
		if (operands.IsEmpty)
			return cost + ScalarizationOverhead(type, false, true, kind);
		let allTypes = scope List<IRType>(), types = scope List<IRType>();
		for (int i < operands.Length)
			allTypes.Add(type);
		FilterOperands(operands, allTypes, types);
		return cost + OperandsScalarizationOverhead(types, kind);
	}

	InstructionCost BroadcastOverhead(IRType type, TargetCostKind kind)
	{
		var cost = GetVectorInstrCost(.ExtractElement, type, kind, 0);
		for (int i < CountOf(type))
			cost += GetVectorInstrCost(.InsertElement, type, kind, i);
		return cost;
	}

	InstructionCost PermuteOverhead(IRType type, TargetCostKind kind)
	{
		InstructionCost cost = 0;
		for (int i < CountOf(type))
			cost += GetVectorInstrCost(.InsertElement, type, kind, i) + GetVectorInstrCost(.ExtractElement, type, kind, i);
		return cost;
	}

	InstructionCost SubvectorOverhead(IRType type, TargetCostKind kind, int index, IRType part, bool isInsertion)
	{
		InstructionCost cost = 0;
		for (int i < CountOf(part))
		{
			cost += GetVectorInstrCost(.ExtractElement, isInsertion ? part : type, kind, isInsertion ? i : i + index);
			cost += GetVectorInstrCost(.InsertElement, isInsertion ? type : part, kind, isInsertion ? i + index : i);
		}
		return cost;
	}

	/// Finds a kind that costs less for a mask.
	protected static ShuffleKind ImproveKind(ShuffleKind kind, Span<int32> mask, IRType from, ref int index, ref IRType subType)
	{
		if (mask.IsEmpty)
			return kind;
		let count = CountOf(from);
		switch (kind)
		{
		case .PermuteSingleSrc:
			if (ShuffleVectorInst.IsReverseMask(mask, count))
				return .Reverse;
			if (ShuffleVectorInst.IsZeroEltSplatMask(mask, count) || IsSplatMask(mask, count, ref index))
				return .Broadcast;
			if (ShuffleVectorInst.IsExtractSubvectorMask(mask, count, ref index) && (index + mask.Length <= count))
			{
				subType = FixedVector(from.ElementType, mask.Length);
				return .ExtractSubvector;
			}
			return kind;
		case .PermuteTwoSrc:
			bool isSingle = true;
			for (let element in mask)
				isSingle &= element < count;
			if (isSingle)
				return ImproveKind(.PermuteSingleSrc, mask, from, ref index, ref subType);
			int partCount = 0;
			if ((mask.Length > 2) && ShuffleVectorInst.IsInsertSubvectorMask(mask, count, ref partCount, ref index))
			{
				if (index + partCount > count)
					return kind;
				subType = FixedVector(from.ElementType, partCount);
				return .InsertSubvector;
			}
			if (ShuffleVectorInst.IsSelectMask(mask, count))
				return .Select;
			if (ShuffleVectorInst.IsTransposeMask(mask, count))
				return .Transpose;
			if (ShuffleVectorInst.IsSpliceMask(mask, count, ref index))
				return .Splice;
			return kind;
		default:
			return kind;
		}
	}

	/// Whether all elements are the same one, which occurs at least twice.
	static bool IsSplatMask(Span<int32> mask, int count, ref int index)
	{
		int32 common = -1;
		int numUses = 0;
		for (let element in mask)
		{
			if (element < 0)
				continue;
			if ((common >= 0) && (common != element))
				return false;
			common = element;
			numUses++;
		}
		if ((numUses < 2) || (common >= 2 * count))
			return false;
		index = common;
		return true;
	}

	public override InstructionCost GetShuffleCost(ShuffleKind shuffleKind, IRType to, IRType from, Span<int32> mask, TargetCostKind kind, int position,
		IRType part, Span<Value> operands = default, Instruction context = null)
	{
		if (from.IsScalableVector)
			return .Invalid;
		var index = position;
		var part;
		switch (ImproveKind(shuffleKind, mask, from, ref index, ref part))
		{
		case .Broadcast: return BroadcastOverhead(from, kind);
		case .Select, .Splice, .Reverse, .Transpose, .PermuteSingleSrc, .PermuteTwoSrc: return PermuteOverhead(from, kind);
		case .ExtractSubvector: return SubvectorOverhead(from, kind, index, part, false);
		case .InsertSubvector: return SubvectorOverhead(to, kind, index, part, true);
		}
	}

	public override InstructionCost GetReplicationShuffleCost(IRType elementType, int factor, int count, TargetCostKind kind, APInt? demanded = null)
	{
		let results = demanded ?? APInt.AllOnes(count * factor);
		return GetScalarizationOverhead(FixedVector(elementType, count), APInt.ScaleBitMask(results, count), false, true, kind) +
			GetScalarizationOverhead(FixedVector(elementType, count * factor), results, true, false, kind);
	}

	public override InstructionCost GetVectorInstrCost(Opcode opcode, IRType vectorType, TargetCostKind kind, int? index, Value operand0 = null, Value operand1 = null) =>
		GetLegalizationCost(vectorType.ElementType).cost;

	// Instructions

	public override InstructionCost GetArithmeticInstrCost(Opcode opcode, IRType type, TargetCostKind kind, OperandValueInfo info1 = default,
		OperandValueInfo info2 = default, Span<Value> operands = default, Instruction context = null)
	{
		if (kind != .RecipThroughput)
			return base.GetArithmeticInstrCost(opcode, type, kind, info1, info2, operands, context);
		if (type.IsScalableVector)
			return .Invalid;
		let lowering = Lowering;
		let op = TargetLowering.InstructionOpcodeToISD(opcode);
		let (count, legal) = GetLegalizationCost(type);
		// Floating point costs twice as much as integers.
		let operationCost = type.IsFPOrFPVector ? 2 : 1;
		if (lowering.IsOperationLegalOrPromote(op, legal))
			return count * operationCost;
		if (!lowering.IsOperationExpand(op, legal))
			return count * 2 * operationCost;
		if ((opcode == .URem) || (opcode == .SRem))
		{
			// x - x / y * y
			let isSigned = opcode == .SRem;
			if (lowering.IsOperationLegalOrCustom(isSigned ? ISD.SDIVREM : ISD.UDIVREM, legal) ||
				lowering.IsOperationLegalOrCustom(isSigned ? ISD.SDIV : ISD.UDIV, legal))
			{
				return GetArithmeticInstrCost(isSigned ? .SDiv : .UDiv, type, kind, info1, info2) + GetArithmeticInstrCost(.Mul, type, kind) +
					GetArithmeticInstrCost(.Sub, type, kind);
			}
		}
		if (type.IsVector)
		{
			let cost = GetArithmeticInstrCost(opcode, type.ElementType, kind, info1, info2, operands, context);
			return ScalarizationOverhead(type, operands, kind) + CountOf(type) * cost;
		}
		return operationCost;
	}

	public override InstructionCost GetCastInstrCost(Opcode opcode, IRType to, IRType from, CastContextHint hint, TargetCostKind kind, Instruction inst = null)
	{
		if (to.IsScalableVector || from.IsScalableVector)
			return .Invalid;
		if (base.GetCastInstrCost(opcode, to, from, hint, kind, inst) == 0)
			return 0;
		let lowering = Lowering;
		let op = TargetLowering.InstructionOpcodeToISD(opcode);
		let toType = TypeOf(to);
		let fromType = TypeOf(from);
		let (fromCount, legalFrom) = GetLegalizationCost(fromType);
		let (toCount, legalTo) = GetLegalizationCost(toType);
		let isSameSize = (fromCount == toCount) && (legalFrom.Bits == legalTo.Bits);
		let isFreeCopy = isSameSize && ((from.IsInteger || from.IsPointer) == (to.IsInteger || to.IsPointer));
		switch (opcode)
		{
		case .Trunc:
			if (lowering.IsTruncateFree(legalFrom, legalTo) || isFreeCopy)
				return 0;
		case .BitCast:
			if (isFreeCopy)
				return 0;
		case .FPExt:
			if ((inst != null) && lowering.IsExtFree(inst))
				return 0;
		case .ZExt, .SExt:
			if ((opcode == .ZExt) && lowering.IsZExtFree(legalFrom, legalTo))
				return 0;
			if ((inst != null) && lowering.IsExtFree(inst))
				return 0;
			// Loads can extend.
			if ((hint == .Normal) && (fromCount == toCount) && lowering.IsLoadExtLegal((opcode == .ZExt) ? .ZExtLoad : .SExtLoad, toType, fromType))
				return 0;
		case .AddrSpaceCast:
			if (IsFreeAddrSpaceCast(from.AddressSpace, to.AddressSpace))
				return 0;
		default:
		}

		if ((fromCount == toCount) && lowering.IsOperationLegalOrPromote(op, legalTo))
			return fromCount;
		if (!from.IsVector && !to.IsVector)
			return !lowering.IsOperationExpand(op, legalTo) ? 1 : 4;
		if (from.IsVector && to.IsVector)
		{
			if (isSameSize)
			{
				// By means of an AND, or of two shifts.
				if (opcode == .ZExt)
					return fromCount;
				if (opcode == .SExt)
					return fromCount * 2;
				if (!lowering.IsOperationExpand(op, legalTo))
					return fromCount;
			}
			let splitsFrom = lowering.GetTypeAction(fromType) == .SplitVector;
			let splitsTo = lowering.GetTypeAction(toType) == .SplitVector;
			if ((splitsFrom || splitsTo) && (CountOf(from) % 2 == 0) && (CountOf(to) % 2 == 0))
			{
				return ((splitsFrom && splitsTo) ? 0 : 1) + 2 * GetCastInstrCost(opcode, FixedVector(to.ElementType, CountOf(to) / 2),
					FixedVector(from.ElementType, CountOf(from) / 2), hint, kind, inst);
			}
			let cost = GetCastInstrCost(opcode, to.ElementType, from.ElementType, hint, kind, inst);
			return ScalarizationOverhead(to, true, true, kind) + CountOf(to) * cost;
		}
		// A bit cast between a vector and a scalar.
		return (from.IsVector ? ScalarizationOverhead(from, false, true, kind) : (InstructionCost)0) +
			(to.IsVector ? ScalarizationOverhead(to, true, false, kind) : (InstructionCost)0);
	}

	protected bool IsFreeAddrSpaceCast(int from, int to) => (Lowering.mTM != null) && Lowering.IsFreeAddrSpaceCast(from, to);

	public override InstructionCost GetCmpSelInstrCost(Opcode opcode, IRType type, IRType conditionType, CmpPredicate? predicate, TargetCostKind kind,
		OperandValueInfo info1 = default, OperandValueInfo info2 = default, Instruction inst = null)
	{
		if (type.IsScalableVector)
			return .Invalid;
		if (TypeOf(type) == .Other)
			return base.GetCmpSelInstrCost(opcode, type, conditionType, predicate, kind, info1, info2, inst);
		let op = (opcode != .Select) ? ISD.SETCC : (conditionType.IsVector ? ISD.VSELECT : ISD.SELECT);
		let (count, legal) = GetLegalizationCost(type);
		if (!(type.IsVector && !legal.IsVector) && !Lowering.IsOperationExpand(op, legal))
			return count;
		if (type.IsVector)
		{
			let cost = GetCmpSelInstrCost(opcode, type.ElementType, conditionType?.ScalarType, predicate, kind, info1, info2, inst);
			return ScalarizationOverhead(type, true, false, kind) + CountOf(type) * cost;
		}
		return 1;
	}

	public override InstructionCost GetMemoryOpCost(Opcode opcode, IRType type, uint64 alignment, int addressSpace, TargetCostKind kind,
		OperandValueInfo info = default, Instruction inst = null)
	{
		let valueType = TypeOf(type);
		if (valueType == .Other)
			return 4;
		if (type.IsScalableVector)
			return .Invalid;
		let (count, legal) = GetLegalizationCost(valueType);
		InstructionCost cost = count;
		if (kind != .RecipThroughput)
			return cost;
		if (type.IsVector && ((int)mLayout.StoreSize(type) * 8 < legal.Bits))
		{
			// The type gets wider than memory. Without instructions for that the elements are accessed one by one.
			let action = (opcode == .Store) ? Lowering.GetTruncStoreAction(legal, valueType) : Lowering.GetLoadExtAction(.ExtLoad, legal, valueType);
			if ((action != .Legal) && (action != .Custom))
				cost += ScalarizationOverhead(type, opcode != .Store, opcode == .Store, kind);
		}
		return cost;
	}

	/// Of accesses that a mask may leave out, one after the other.
	protected InstructionCost MaskedMemoryOpCost(Opcode opcode, IRType type, uint64 alignment, bool hasVariableMask, bool isGatherScatter,
		TargetCostKind kind, int addressSpace = 0)
	{
		if (type.IsScalableVector)
			return .Invalid;
		let context = type.mContext;
		let count = CountOf(type);
		InstructionCost cost = isGatherScatter ? ScalarizationOverhead(FixedVector(context.GetPointer(0), count), false, true, kind) : 0;
		cost += count * GetMemoryOpCost(opcode, type.ElementType, alignment, addressSpace, kind);
		cost += ScalarizationOverhead(type, opcode != .Store, opcode == .Store, kind);
		if (hasVariableMask)
		{
			cost += ScalarizationOverhead(FixedVector(context.GetInt(1), count), false, true, kind) +
				count * (GetCFInstrCost(.Br, kind) + GetCFInstrCost(.PHI, kind));
		}
		return cost;
	}

	/// Of an intrinsic that accesses memory. The pointer is only of interest for gather and scatter.
	protected virtual InstructionCost GetMemIntrinsicCost(StringView name, IRType type, Value pointer, bool hasVariableMask, uint64 alignment, int addressSpace,
		TargetCostKind kind)
	{
		switch (name)
		{
		case "llvm.masked.gather", "llvm.experimental.vp.strided.load", "llvm.masked.expandload":
			return MaskedMemoryOpCost(.Load, type, alignment, hasVariableMask, true, kind);
		case "llvm.masked.scatter", "llvm.experimental.vp.strided.store", "llvm.masked.compressstore":
			return MaskedMemoryOpCost(.Store, type, alignment, hasVariableMask, true, kind);
		case "llvm.masked.load": return MaskedMemoryOpCost(.Load, type, alignment, true, false, kind);
		case "llvm.masked.store": return MaskedMemoryOpCost(.Store, type, alignment, true, false, kind);
		default: return .Invalid;
		}
	}

	// Reductions

	InstructionCost TreeReductionCost(Opcode opcode, IRType vectorType, TargetCostKind kind)
	{
		var type = vectorType;
		if (type.IsScalableVector)
			return .Invalid;
		let element = type.ElementType;
		int count = CountOf(type);
		if (((opcode == .Or) || (opcode == .And)) && element.IsIntegerOf(1) && (count >= 2))
		{
			// Compares all bits at once.
			let bits = type.mContext.GetInt(count);
			return GetCastInstrCost(.BitCast, bits, type, .None, kind) + GetCmpSelInstrCost(.ICmp, bits, type.mContext.GetInt(1), null, kind);
		}
		return ReductionTree(type, kind, scope [&] (part) => GetArithmeticInstrCost(opcode, part, kind));
	}

	/// Combines halves until one element is left, which are vectors of the same legal size in the end.
	InstructionCost ReductionTree(IRType vectorType, TargetCostKind kind, delegate InstructionCost(IRType) operationCost)
	{
		var type = vectorType;
		int count = CountOf(type);
		int levels = 0;
		while ((count >> (levels + 1)) != 0)
			levels++;
		InstructionCost cost = 0;
		let legal = GetLegalizationCost(type).type;
		let legalCount = legal.IsVector ? legal.Count : 1;
		while (count > legalCount)
		{
			count /= 2;
			let half = FixedVector(type.ElementType, count);
			cost += GetShuffleCost(.ExtractSubvector, half, type, default, kind, count, half) + operationCost(half);
			type = half;
			levels--;
		}
		cost += levels * GetShuffleCost(.PermuteSingleSrc, type, type, default, kind, 0, type) + levels * operationCost(type);
		return cost + GetVectorInstrCost(.ExtractElement, type, kind, 0);
	}

	/// The order matters unless the operations may be reassociated.
	protected static bool RequiresOrderedReduction(InstFlags? flags) => flags.HasValue && !flags.Value.HasFlag(.Reassoc);

	public override InstructionCost GetArithmeticReductionCost(Opcode opcode, IRType type, TargetCostKind kind, InstFlags? flags = null)
	{
		if (!RequiresOrderedReduction(flags))
			return TreeReductionCost(opcode, type, kind);
		return ScalarizationOverhead(type, false, true, kind) + GetArithmeticInstrCost(opcode, type.ElementType, kind) * CountOf(type);
	}

	/// The name is that of the intrinsic for two operands.
	protected virtual InstructionCost GetMinMaxReductionCost(StringView name, IRType type, InstFlags flags, TargetCostKind kind) =>
		ReductionTree(type, kind, scope [&] (part) => GetBasicIntrinsicCost(scope .(name, part, scope IRType[](part, part), flags), kind));

	public override InstructionCost GetExtendedReductionCost(Opcode opcode, bool isUnsigned, IRType result, IRType type, TargetCostKind kind)
	{
		if (isUnsigned && (opcode == .Add) && type.ElementType.IsIntegerOf(1))
		{
			// Counts the bits.
			let bits = type.mContext.GetInt(CountOf(type));
			return GetCastInstrCost(.BitCast, bits, type, .None, kind) + GetIntrinsicCost(scope .("llvm.ctpop", bits, scope IRType[](bits)), kind);
		}
		let extended = FixedVector(result, CountOf(type));
		return GetArithmeticReductionCost(opcode, extended, kind) + GetCastInstrCost(isUnsigned ? .ZExt : .SExt, extended, type, .None, kind);
	}

	public override InstructionCost GetMulAccReductionCost(bool isUnsigned, Opcode opcode, IRType result, IRType type, TargetCostKind kind)
	{
		let extended = FixedVector(result, CountOf(type));
		return GetArithmeticReductionCost(opcode, extended, kind) + GetArithmeticInstrCost(.Mul, extended, kind) +
			2 * GetCastInstrCost(isUnsigned ? .ZExt : .SExt, extended, type, .None, kind);
	}
}
