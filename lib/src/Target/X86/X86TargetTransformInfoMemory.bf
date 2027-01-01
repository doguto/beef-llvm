// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86TargetTransformInfo.cpp (memory accesses, vectors of scalars and reductions)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

extension X86TTIImpl
{
	const int cLaneBits = 128;

	public override InstructionCost GetScalarizationOverhead(IRType type, APInt demandedElements, bool isInsert, bool isExtract, TargetCostKind kind)
	{
		if (type.IsScalableVector)
			return .Invalid;
		let (count, legal) = GetLegalizationCost(type);
		let scalar = legal.IsVector ? legal.Scalar : legal;
		let hasSeveralLanes = legal.IsVector && (legal.Bits > cLaneBits);
		// All of the elements that the registers have, and those of a lane.
		let wholeCount = legal.IsVector ? legal.Count * count : 0;
		let lanesPerRegister = legal.Bits / cLaneBits;
		let laneCount = lanesPerRegister * count;
		let perLane = hasSeveralLanes ? wholeCount / laneCount : 0;
		APInt whole = hasSeveralLanes ? demandedElements.ZExt(wholeCount) : demandedElements;
		IRType lane = hasSeveralLanes ? FixedVector(type.ElementType, perLane) : null;
		InstructionCost cost = 0;
		if (isInsert)
		{
			if (((scalar == .i16) && Has(.SSE2)) || ((scalar.IsInteger || (scalar == .f32)) && Has(.SSE41)))
			{
				if (!hasSeveralLanes)
					cost += base.GetScalarizationOverhead(type, demandedElements, true, false, kind);
				else
				{
					for (int i < laneCount)
					{
						let elements = whole.LShr(perLane * i).Trunc(perLane);
						if (elements.IsZero)
							continue;
						// The others have to be kept.
						if (!elements.IsAllOnes)
							cost += GetShuffleCost(.ExtractSubvector, type, type, default, kind, i * perLane, lane);
						cost += base.GetScalarizationOverhead(lane, elements, true, false, kind);
					}
					let lanes = APInt.ScaleBitMask(whole, laneCount);
					let wholeRegisters = APInt.ScaleBitMask(lanes, count, true);
					for (int i < laneCount)
					{
						// The lowest lane of a new register is there already.
						if (lanes[i] && !((i % lanesPerRegister == 0) && wholeRegisters[i / lanesPerRegister]))
							cost += GetShuffleCost(.InsertSubvector, type, type, default, kind, i * perLane, lane);
					}
				}
			}
			else if (legal.IsVector)
			{
				// Moves to registers of their own, which are then put together.
				if (type.IsIntOrIntVector)
					cost += demandedElements.PopCount();
				cost += (Math.Min(legal.Count, MathExtras.PowerOf2Ceil(CountOf(type))) - 1) * count;
			}
		}
		if (isExtract)
		{
			// MOVMSK gets all of the bits at once.
			if (!isInsert && (type.ScalarSizeInBits == 1) && !Has(.AVX512))
			{
				let most = Has(.AVX2) ? 32 : 16;
				return (CountOf(type) + most - 1) / most;
			}
			if (hasSeveralLanes)
			{
				for (int i < laneCount)
				{
					let elements = whole.LShr(perLane * i).Trunc(perLane);
					if (elements.IsZero)
						continue;
					cost += GetShuffleCost(.ExtractSubvector, type, type, default, kind, i * perLane, lane) +
						base.GetScalarizationOverhead(lane, elements, false, true, kind);
				}
				return cost;
			}
			cost += base.GetScalarizationOverhead(type, demandedElements, false, true, kind);
		}
		return cost;
	}

	public override InstructionCost GetReplicationShuffleCost(IRType elementType, int factor, int count, TargetCostKind kind, APInt? demanded = null)
	{
		let bits = (int)mLayout.SizeInBits(elementType);
		let context = elementType.mContext;
		let element = context.GetInt(bits);
		InstructionCost Fallback() => base.GetReplicationShuffleCost(element, factor, count, kind, demanded);
		if (!Has(.AVX512))
			return Fallback();
		var promotedBits = bits;
		switch (bits)
		{
		case 32, 64:
		case 16:
			if (!Has(.BWI))
				promotedBits = 32;
		case 8:
			if (!Has(.VBMI))
				promotedBits = 32;
		case 1: promotedBits = !Has(.BWI) ? 32 : (Has(.VBMI) ? 8 : 16);
		default: return Fallback();
		}
		let promoted = context.GetInt(promotedBits);
		let source = FixedVector(element, count), dest = FixedVector(element, count * factor);
		let promotedSource = FixedVector(promoted, count), promotedDest = FixedVector(promoted, count * factor);
		let legal = GetLegalizationCost(dest).type;
		if (!GetLegalizationCost(source).type.IsVector || !GetLegalizationCost(promotedSource).type.IsVector ||
			!GetLegalizationCost(promotedDest).type.IsVector || !legal.IsVector)
			return Fallback();
		if (promotedBits != bits)
		{
			return GetCastInstrCost(.SExt, promotedSource, source, .None, kind) + GetCastInstrCost(.Trunc, dest, promotedDest, .None, kind) +
				GetReplicationShuffleCost(promoted, factor, count, kind, demanded);
		}
		let single = FixedVector(element, legal.Count);
		int numVectors = (count * factor + legal.Count - 1) / legal.Count;
		if (demanded.HasValue)
			numVectors = APInt.ScaleBitMask(demanded.Value.ZExt(numVectors * legal.Count), numVectors).PopCount();
		return numVectors * GetShuffleCost(.PermuteSingleSrc, single, single, default, kind, 0, null);
	}

	public override InstructionCost GetMemoryOpCost(Opcode opcode, IRType type, uint64 alignment, int addressSpace, TargetCostKind kind,
		OperandValueInfo info = default, Instruction inst = null)
	{
		if (kind != .RecipThroughput)
		{
			// A store with an index register takes two micro-operations.
			if ((inst != null) && (inst.mOpcode == .Store))
			{
				if (let gep = ((MemoryInst)inst).Pointer as GetElementPtrInst)
				{
					for (int i = 1; i < gep.NumOperands; i++)
					{
						if (!(gep.GetOperand(i) is Constant))
							return 2;
					}
				}
			}
			return cBasic;
		}
		let valueType = TypeOf(type);
		if ((valueType == .Other) || type.IsScalableVector)
			return base.GetMemoryOpCost(opcode, type, alignment, addressSpace, kind, info, inst);
		let (count, legal) = GetLegalizationCost(valueType);
		InstructionCost cost = 0;
		// The constant has to be loaded.
		if ((opcode == .Store) && info.IsConstant)
			cost += GetMemoryOpCost(.Load, type, mLayout.ABIAlign(type), 0, kind, info);
		if (!type.IsVector || !legal.IsVector)
			return (legal.IsFloatingPoint ? cost : 0) + count;

		let isLoad = opcode == .Load;
		let element = type.ElementType;
		let elementBits = (int)mLayout.SizeInBits(element);
		let total = CountOf(type);
		if (cLaneBits % elementBits != 0)
			return base.GetMemoryOpCost(opcode, type, alignment, addressSpace, kind, info, inst);
		let perLane = cLaneBits / elementBits;
		let largest = (legal.Bits + 7) / 8;
		var alignment;
		int done = 0;
		// Elements that the current register still has or has room for.
		int left = 0;
		// Uses registers as large as possible, then smaller ones for the rest.
		for (int bytes = largest; done < total; bytes /= 2)
		{
			if (bytes * 8 % elementBits != 0)
				return base.GetMemoryOpCost(opcode, type, alignment, addressSpace, kind, info, inst);
			let perOperation = bytes * 8 / elementBits;
			let register = FixedVector(element, Math.Max(perOperation, perLane));
			let coalesced = (perOperation == 1) ? register : FixedVector(type.mContext.GetInt(elementBits * perOperation), CountOf(register) / perOperation);
			while (done < total)
			{
				// A load may read more if it is aligned.
				if ((total - done < perOperation) && (!isLoad || (alignment < (uint64)bytes)) && (bytes != 1))
					break;
				cost += (((bytes == 32) && Has(.SlowUAMem32)) || (bytes < 4)) ? 2 : 1;
				// All registers get the same.
				if (isLoad && info.IsUniform)
					return cost;
				let isFirst = done % legal.Count == 0;
				if (left == 0)
				{
					left = CountOf(register);
					if (!isFirst)
						cost += GetShuffleCost(isLoad ? .InsertSubvector : .ExtractSubvector, type, type, default, kind, done, register);
				}
				if ((bytes <= 4) && !isFirst)
				{
					let demanded = APInt.OneBit(CountOf(coalesced), done % perLane / perOperation);
					cost += GetScalarizationOverhead(coalesced, demanded, isLoad, !isLoad, kind);
				}
				left -= perOperation;
				done += perOperation;
				alignment = Math.Min(alignment, (uint64)bytes);
			}
		}
		return cost;
	}

	protected override InstructionCost GetMemIntrinsicCost(StringView name, IRType type, Value pointer, bool hasVariableMask, uint64 alignment, int addressSpace,
		TargetCostKind kind)
	{
		switch (name)
		{
		case "llvm.masked.gather":
			if (IsLegalMaskedGather(type, alignment) && !ForceScalarizeMaskedGather(type, alignment))
				return GatherScatterCost(.Load, type, pointer, alignment, kind);
		case "llvm.masked.scatter":
			if (IsLegalMaskedScatter(type, alignment) && !ForceScalarizeMaskedScatter(type, alignment))
				return GatherScatterCost(.Store, type, pointer, alignment, kind);
		case "llvm.masked.load": return MaskedLoadStoreCost(.Load, type, alignment, addressSpace, kind);
		case "llvm.masked.store": return MaskedLoadStoreCost(.Store, type, alignment, addressSpace, kind);
		}
		return base.GetMemIntrinsicCost(name, type, pointer, hasVariableMask, alignment, addressSpace, kind);
	}

	InstructionCost MaskedLoadStoreCost(Opcode opcode, IRType type, uint64 alignment, int addressSpace, TargetCostKind kind)
	{
		if (!type.IsVector)
			return GetMemoryOpCost(opcode, type, alignment, addressSpace, kind);
		if (type.IsScalableVector)
			return .Invalid;
		let isLoad = opcode == .Load;
		let count = CountOf(type);
		let byte = type.mContext.GetInt(8);
		let mask = FixedVector(byte, count);
		if (!(isLoad ? IsLegalMaskedLoad(type, alignment) : IsLegalMaskedStore(type, alignment)))
		{
			// A comparison, a branch and an access for each element.
			return count * base.GetMemoryOpCost(opcode, type.ElementType, alignment, addressSpace, kind) +
				GetScalarizationOverhead(type, .AllOnes(count), isLoad, !isLoad, kind) + GetScalarizationOverhead(mask, .AllOnes(count), false, true, kind) +
				count * (GetCFInstrCost(.Br, kind) + GetCmpSelInstrCost(.ICmp, byte, null, null, kind));
		}
		let (parts, legal) = GetLegalizationCost(type);
		if ((legal == .i16) || (legal == .i32) || (legal == .i64))
			return parts;
		let valueType = TypeOf(type);
		InstructionCost cost = 0;
		if (valueType.IsSimple && (legal != valueType) && (legal.Count == count))
		{
			// The elements get wider, and so does the mask.
			cost += GetShuffleCost(.PermuteTwoSrc, type, type, default, kind, 0, null) + GetShuffleCost(.PermuteTwoSrc, mask, mask, default, kind, 0, null);
		}
		else if (parts * legal.Count > count)
		{
			// The rest of the mask has to be cleared.
			let wholeMask = FixedVector(byte, parts * legal.Count);
			cost += GetShuffleCost(.InsertSubvector, wholeMask, wholeMask, default, kind, 0, mask);
		}
		return cost + parts * (Has(.AVX512) ? 1 : (isLoad ? 2 : 8));
	}

	/// The width of the index that the addresses of a gather or scatter need.
	int IndexBits(Value pointer)
	{
		let bits = mLayout.PointerBits(0);
		let gep = pointer as GetElementPtrInst;
		if ((bits < 64) || (gep == null))
			return bits;
		let start = gep.GetOperand(0);
		if (start.mType.IsVector && (VectorUtils.GetSplatValue(start) == null))
			return bits;
		int variable = 0;
		for (int i = 1; i < gep.NumOperands; i++)
		{
			let index = gep.GetOperand(i);
			if (index is Constant)
				continue;
			if (((index.mType.ScalarSizeInBits == 64) && ((index as Instruction)?.mOpcode != .SExt)) || (++variable > 1))
				return bits;
		}
		return 32;
	}

	InstructionCost GatherScatterCost(Opcode opcode, IRType type, Value pointer, uint64 alignment, TargetCostKind kind)
	{
		let count = CountOf(type);
		let addressSpace = pointer.mType.ScalarType.AddressSpace;
		let indexBits = (Has(.AVX512) && (count >= 16)) ? IndexBits(pointer) : mLayout.PointerBits(0);
		let parts = Math.Max(GetLegalizationCost(FixedVector(type.mContext.GetInt(indexBits), count)).cost, GetLegalizationCost(type).cost);
		if (parts > 1)
			return parts * GatherScatterCost(opcode, FixedVector(type.ElementType, count / parts), pointer, alignment, kind);
		if (kind == .CodeSize)
			return 1;
		let isFast = Has(.AVX512) || ((opcode == .Load) && Has(.AVX2) && Has(.FastGather));
		return (isFast ? 2 : 1024) + count * GetMemoryOpCost(opcode, type.ElementType, alignment, addressSpace, kind);
	}

	// Reductions

	struct Entry : this(X86CostOp op, MVT type, int cost);

	static int? Find(Span<Entry> table, X86CostOp op, EVT type)
	{
		for (let entry in table)
		{
			if ((entry.op == op) && (entry.type == type))
				return entry.cost;
		}
		return null;
	}

	const Entry[2] cReductionSLM = .(.(.FADD, .v2f64, 3), .(.ADD, .v2i64, 5));
	const Entry[13] cReductionSSE2 = .(.(.FADD, .v2f64, 2), .(.FADD, .v2f32, 2), .(.FADD, .v4f32, 4), .(.ADD, .v2i64, 2), .(.ADD, .v2i32, 2),
		.(.ADD, .v4i32, 3), .(.ADD, .v2i16, 2), .(.ADD, .v4i16, 3), .(.ADD, .v8i16, 4), .(.ADD, .v2i8, 2), .(.ADD, .v4i8, 2), .(.ADD, .v8i8, 2),
		.(.ADD, .v16i8, 3));
	const Entry[8] cReductionAVX1 = .(.(.FADD, .v4f64, 3), .(.FADD, .v4f32, 3), .(.FADD, .v8f32, 4), .(.ADD, .v2i64, 1), .(.ADD, .v4i64, 3),
		.(.ADD, .v8i32, 5), .(.ADD, .v16i16, 5), .(.ADD, .v32i8, 4));

	const Entry[3] cMinMaxSSE2 = .(.(.UMIN, .v2i16, 5), .(.UMIN, .v4i16, 7), .(.UMIN, .v8i16, 9));
	const Entry[14] cMinMaxSSE41 = .(.(.SMIN, .v2i16, 3), .(.SMIN, .v4i16, 5), .(.UMIN, .v2i16, 5), .(.UMIN, .v4i16, 7), .(.SMIN, .v8i16, 4),
		.(.UMIN, .v8i16, 4), .(.SMIN, .v2i8, 3), .(.SMIN, .v4i8, 5), .(.SMIN, .v8i8, 7), .(.SMIN, .v16i8, 6), .(.UMIN, .v2i8, 3), .(.UMIN, .v4i8, 5),
		.(.UMIN, .v8i8, 7), .(.UMIN, .v16i8, 6));
	const Entry[4] cMinMaxAVX1 = .(.(.SMIN, .v16i16, 6), .(.UMIN, .v16i16, 6), .(.SMIN, .v32i8, 8), .(.UMIN, .v32i8, 8));
	const Entry[4] cMinMaxAVX512BW = .(.(.SMIN, .v32i16, 8), .(.UMIN, .v32i16, 8), .(.SMIN, .v64i8, 10), .(.UMIN, .v64i8, 10));

	int? FindReduction(X86CostOp op, EVT type)
	{
		int? found = null;
		if (Has(.UseSLMArithCosts))
			found = Find(cReductionSLM, op, type);
		if ((found == null) && Has(.AVX))
			found = Find(cReductionAVX1, op, type);
		if ((found == null) && Has(.SSE2))
			found = Find(cReductionSSE2, op, type);
		return found;
	}

	int? FindMinMaxReduction(X86CostOp op, EVT type)
	{
		int? found = null;
		if (Has(.BWI))
			found = Find(cMinMaxAVX512BW, op, type);
		if ((found == null) && Has(.AVX))
			found = Find(cMinMaxAVX1, op, type);
		if ((found == null) && Has(.SSE41))
			found = Find(cMinMaxSSE41, op, type);
		if ((found == null) && Has(.SSE2))
			found = Find(cMinMaxSSE2, op, type);
		return found;
	}

	/// To tell whether all or any of the bits are set. The type is that of the comparison that gave them, if that was wider.
	int? FindBoolReduction(EVT type)
	{
		if (!type.IsVector)
			return null;
		if (Has(.AVX512) && (type.Scalar == .i1) && (type.Count >= 2))
		{
			// KSHIFT and an operation for each half.
			int levels = 0;
			while ((2 << levels) <= type.Count)
				levels++;
			return 2 * levels + 1;
		}
		if (type.Scalar.IsInteger && (type.Scalar != .i1))
		{
			if ((type.Bits == 256) && Has(.AVX))
				return ((type.ScalarBits >= 32) || Has(.AVX2)) ? 2 : 4;
			if ((type.Bits == 128) && Has(.SSE2))
				return 2;
		}
		return null;
	}

	/// Combines halves until one element is left, with shuffles or shifts for what is smaller than a register.
	InstructionCost ReduceHalves(IRType vectorType, TargetCostKind kind, TargetCostKind shiftKind, delegate InstructionCost(IRType) operationCost)
	{
		let context = vectorType.mContext;
		let element = vectorType.ElementType;
		let elementBits = element.ScalarSizeInBits;
		var type = vectorType;
		InstructionCost cost = 0;
		for (int count = CountOf(vectorType); count > 1;)
		{
			let size = count * elementBits;
			count /= 2;
			if (size > cLaneBits)
			{
				let half = FixedVector(element, count);
				cost += GetShuffleCost(.ExtractSubvector, type, type, default, kind, count, half);
				type = half;
			}
			else if (size >= 64)
			{
				// Upstream takes integers here even for floating point.
				let shuffled = (size == 128) ? FixedVector(context.GetInt(64), 2) : FixedVector(context.GetInt(32), 4);
				cost += GetShuffleCost(.PermuteSingleSrc, shuffled, shuffled, default, kind, 0, null);
			}
			else
				cost += GetArithmeticInstrCost(.LShr, FixedVector(context.GetInt(size), 128 / size), shiftKind, default, .(.UniformConstant, .None));
			cost += operationCost(type);
		}
		return cost + GetVectorInstrCost(.ExtractElement, type, kind, 0);
	}

	public override InstructionCost GetArithmeticReductionCost(Opcode opcode, IRType type, TargetCostKind kind, InstFlags? flags = null)
	{
		if (type.IsScalableVector)
			return .Invalid;
		if (RequiresOrderedReduction(flags))
			return base.GetArithmeticReductionCost(opcode, type, kind, flags);
		let op = OpOf(opcode).Value;
		if (let cost = FindReduction(op, TypeOf(type)))
			return cost;
		let (parts, legal) = GetLegalizationCost(type);
		let count = CountOf(type);
		if ((op == .MUL) && (legal.ScalarBits == 8) && legal.IsInteger)
		{
			// Products of bytes are made as words.
			let wide = FixedVector(type.mContext.GetInt(16), count);
			return GetCastInstrCost(.ZExt, wide, type, .None, kind) + GetArithmeticReductionCost(opcode, wide, kind, flags);
		}
		// Combines the registers first.
		let isSplit = (parts != 1) && legal.IsVector && (legal.Count < count);
		let register = isSplit ? FixedVector(type.ElementType, legal.Count) : type;
		InstructionCost cost = isSplit ? GetArithmeticInstrCost(opcode, register, kind) * (parts - 1) : 0;
		if (let last = FindReduction(op, legal))
			return cost + last;
		if (type.ElementType.IsIntegerOf(1))
		{
			if ((op == .AND) || (op == .OR))
			{
				if (let last = FindBoolReduction(legal))
					return cost + last;
			}
			return base.GetArithmeticReductionCost(opcode, type, kind, flags);
		}
		if (!MathExtras.IsPowerOf2((uint64)count) || (type.ScalarSizeInBits != legal.ScalarBits))
			return base.GetArithmeticReductionCost(opcode, type, kind, flags);
		return cost + ReduceHalves(register, kind, kind, scope [&] (part) => GetArithmeticInstrCost(opcode, part, kind));
	}

	protected override InstructionCost GetMinMaxReductionCost(StringView name, IRType type, InstFlags flags, TargetCostKind kind)
	{
		let (parts, legal) = GetLegalizationCost(type);
		let count = CountOf(type);
		// Floating point is in no table.
		X86CostOp? op = null;
		if (type.IsIntOrIntVector)
			op = ((name == "llvm.umin") || (name == "llvm.umax")) ? .UMIN : .SMIN;
		if (op.HasValue)
		{
			if (let cost = FindMinMaxReduction(op.Value, TypeOf(type)))
				return cost;
		}
		InstructionCost Operation(IRType part) => GetIntrinsicCost(scope .(name, part, scope IRType[](part, part), flags), kind);
		let isSplit = (parts != 1) && legal.IsVector && (legal.Count < count);
		let register = isSplit ? FixedVector(type.ElementType, legal.Count) : type;
		InstructionCost cost = isSplit ? Operation(register) * (parts - 1) : 0;
		if (op.HasValue)
		{
			if (let last = FindMinMaxReduction(op.Value, legal))
				return cost + last;
		}
		if (!MathExtras.IsPowerOf2((uint64)count) || (type.ScalarSizeInBits != legal.ScalarBits))
			return base.GetMinMaxReductionCost(name, type, flags, kind);
		return cost + ReduceHalves(register, kind, .RecipThroughput, scope => Operation);
	}
}
