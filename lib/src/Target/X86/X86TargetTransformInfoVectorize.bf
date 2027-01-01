// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86TargetTransformInfo.cpp: what the loop vectorizer asks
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
	const int cGPRClass = 0, cVectorClass = 1, cScalarFPClass = 2;

	public override int GetNumberOfRegisters(int registerClass)
	{
		if ((registerClass == cVectorClass) && !mSubtarget.HasSSE1)
			return 0;
		if (!mSubtarget.mIs64Bit)
			return 8;
		return (((registerClass == cGPRClass) && Has(.EGPR)) || ((registerClass != cGPRClass) && Has(.AVX512))) ? 32 : 16;
	}

	public override int GetRegisterClassForType(bool isVector, IRType type) =>
		isVector ? cVectorClass : (((type != null) && type.IsFloatingPoint) ? cScalarFPClass : cGPRClass);

	public override int GetMaxInterleaveFactor(ElementCount count)
	{
		if (count.IsScalar || Has(.ProcIntelAtom))
			return 1;
		return Has(.AVX) ? 4 : 2;
	}

	/// Code without vectors has to be clearly better to be worth computing many addresses as vectors and taking them apart.
	public override InstructionCost GetAddressComputationCost(IRType pointerType, ScalarEvolution evolution, SCEV pointer, TargetCostKind kind)
	{
		const int cVectorInstsToHideOverhead = 10;
		if (pointerType.IsVector && (evolution != null) && !Has(.AVX2))
		{
			let recurrence = pointer as SCEVAddRecExpr;
			if (recurrence == null)
				return cVectorInstsToHideOverhead;
			if (!(recurrence.GetStepRecurrence(evolution) is SCEVConstant))
				return 1;
		}
		return 0;
	}

	public override bool PrefersVectorizedAddressing => SupportsGather;
	public override bool EnableInterleavedAccessVectorization => !Has(.ProcIntelAtom);

	public override bool IsLegalNTLoad(IRType type, uint64 alignment)
	{
		let size = (uint64)mLayout.StoreSize(type);
		if ((alignment < size) || ((size != 16) && (size != 32)))
			return false;
		return (size == 16) ? mSubtarget.HasSSE1 : Has(.AVX2);
	}

	public override bool IsLegalNTStore(IRType type, uint64 alignment)
	{
		let size = (uint64)mLayout.StoreSize(type);
		if (Has(.SSE4A) && ((type.mKind == .Float) || (type.mKind == .Double)))
			return true;
		if ((alignment < size) || (size < 4) || (size > 32) || !MathExtras.IsPowerOf2(size))
			return false;
		if (size == 32)
			return Has(.AVX);
		return (size != 16) || mSubtarget.HasSSE1;
	}

	// Interleaved accesses

	struct InterleaveEntry : this(uint8 factor, MVT type, uint8 cost);

	/// By the number of interleaved vectors and the type of one of them, without the cost of the memory accesses
	const InterleaveEntry[71] cLoadAVX2 = .(.(2, .v2i8, 2), .(2, .v4i8, 2), .(2, .v8i8, 2), .(2, .v16i8, 4), .(2, .v32i8, 6), .(2, .v8i16, 6),
		.(2, .v16i16, 9), .(2, .v32i16, 18), .(2, .v8i32, 4), .(2, .v16i32, 8), .(2, .v32i32, 16), .(2, .v4i64, 4), .(2, .v8i64, 8), .(2, .v16i64, 16),
		.(2, .v32i64, 32), .(3, .v2i8, 3), .(3, .v4i8, 3), .(3, .v8i8, 6), .(3, .v16i8, 11), .(3, .v32i8, 14), .(3, .v2i16, 5), .(3, .v4i16, 7),
		.(3, .v8i16, 9), .(3, .v16i16, 28), .(3, .v32i16, 56), .(3, .v2i32, 3), .(3, .v4i32, 3), .(3, .v8i32, 7), .(3, .v16i32, 14), .(3, .v32i32, 32),
		.(3, .v2i64, 1), .(3, .v4i64, 5), .(3, .v8i64, 10), .(3, .v16i64, 20), .(4, .v2i8, 4), .(4, .v4i8, 4), .(4, .v8i8, 12), .(4, .v16i8, 24),
		.(4, .v32i8, 56), .(4, .v2i16, 6), .(4, .v4i16, 17), .(4, .v8i16, 33), .(4, .v16i16, 75), .(4, .v32i16, 150), .(4, .v2i32, 4), .(4, .v4i32, 8),
		.(4, .v8i32, 16), .(4, .v16i32, 32), .(4, .v32i32, 68), .(4, .v2i64, 6), .(4, .v4i64, 8), .(4, .v8i64, 20), .(4, .v16i64, 40), .(6, .v2i8, 6),
		.(6, .v4i8, 14), .(6, .v8i8, 18), .(6, .v16i8, 43), .(6, .v32i8, 82), .(6, .v2i16, 13), .(6, .v4i16, 9), .(6, .v8i16, 39), .(6, .v16i16, 106),
		.(6, .v32i16, 212), .(6, .v2i32, 6), .(6, .v4i32, 15), .(6, .v8i32, 31), .(6, .v16i32, 64), .(6, .v2i64, 6), .(6, .v4i64, 18), .(6, .v8i64, 36),
		.(8, .v8i32, 40));
	const InterleaveEntry[1] cLoadSSSE3 = .(.(2, .v4i16, 2));
	const InterleaveEntry[5] cLoadSSE2 = .(.(2, .v2i16, 2), .(2, .v4i16, 7), .(2, .v2i32, 2), .(2, .v4i32, 2), .(2, .v2i64, 2));
	const InterleaveEntry[69] cStoreAVX2 = .(.(2, .v16i8, 3), .(2, .v32i8, 4), .(2, .v8i16, 3), .(2, .v16i16, 4), .(2, .v32i16, 8), .(2, .v4i32, 2),
		.(2, .v8i32, 4), .(2, .v16i32, 8), .(2, .v32i32, 16), .(2, .v2i64, 2), .(2, .v4i64, 4), .(2, .v8i64, 8), .(2, .v16i64, 16), .(2, .v32i64, 32),
		.(3, .v2i8, 4), .(3, .v4i8, 4), .(3, .v8i8, 6), .(3, .v16i8, 11), .(3, .v32i8, 13), .(3, .v2i16, 4), .(3, .v4i16, 6), .(3, .v8i16, 12),
		.(3, .v16i16, 27), .(3, .v32i16, 54), .(3, .v2i32, 4), .(3, .v4i32, 5), .(3, .v8i32, 11), .(3, .v16i32, 22), .(3, .v32i32, 48), .(3, .v2i64, 4),
		.(3, .v4i64, 6), .(3, .v8i64, 12), .(3, .v16i64, 24), .(4, .v2i8, 4), .(4, .v4i8, 4), .(4, .v8i8, 4), .(4, .v16i8, 8), .(4, .v32i8, 12),
		.(4, .v2i16, 2), .(4, .v4i16, 6), .(4, .v8i16, 10), .(4, .v16i16, 32), .(4, .v32i16, 64), .(4, .v2i32, 5), .(4, .v4i32, 6), .(4, .v8i32, 16),
		.(4, .v16i32, 32), .(4, .v32i32, 64), .(4, .v2i64, 6), .(4, .v4i64, 8), .(4, .v8i64, 20), .(4, .v16i64, 40), .(6, .v2i8, 7), .(6, .v4i8, 9),
		.(6, .v8i8, 16), .(6, .v16i8, 27), .(6, .v32i8, 90), .(6, .v2i16, 10), .(6, .v4i16, 15), .(6, .v8i16, 21), .(6, .v16i16, 58), .(6, .v32i16, 90),
		.(6, .v2i32, 9), .(6, .v4i32, 12), .(6, .v8i32, 33), .(6, .v16i32, 66), .(6, .v2i64, 8), .(6, .v4i64, 15), .(6, .v8i64, 30));
	const InterleaveEntry[6] cStoreSSE2 = .(.(2, .v2i8, 1), .(2, .v4i8, 1), .(2, .v8i8, 1), .(2, .v2i16, 1), .(2, .v4i16, 1), .(2, .v2i32, 1));
	const InterleaveEntry[3] cLoadAVX512 = .(.(3, .v16i8, 12), .(3, .v32i8, 14), .(3, .v64i8, 22));
	const InterleaveEntry[7] cStoreAVX512 = .(.(3, .v16i8, 12), .(3, .v32i8, 14), .(3, .v64i8, 26), .(4, .v8i8, 10), .(4, .v16i8, 11), .(4, .v32i8, 14),
		.(4, .v64i8, 24));

	static int? Find(Span<InterleaveEntry> table, int factor, EVT type)
	{
		for (let entry in table)
		{
			if ((entry.factor == factor) && (entry.type == type))
				return entry.cost;
		}
		return null;
	}

	public override InstructionCost GetInterleavedMemoryOpCost(Opcode opcode, IRType type, int factor, Span<int> indices, uint64 alignment, int addressSpace,
		TargetCostKind kind, bool usesMaskForCondition = false, bool usesMaskForGaps = false)
	{
		InstructionCost Basic() =>
			base.GetInterleavedMemoryOpCost(opcode, type, factor, indices, alignment, addressSpace, kind, usesMaskForCondition, usesMaskForGaps);

		var element = type.ElementType;
		if (Has(.AVX512))
		{
			bool isSupported = false;
			switch (element.mKind)
			{
			case .Float, .Double, .Pointer: isSupported = true;
			case .Half: isSupported = Has(.BWI);
			case .BFloat: isSupported = Has(.BF16);
			case .Integer:
				let width = element.BitWidth;
				isSupported = (width == 64) || (width == 32) || (((width == 16) || (width == 8)) && Has(.BWI));
			default:
			}
			if (isSupported)
			{
				return InterleavedCostAVX512(opcode, type, factor, indices, alignment, addressSpace, kind, usesMaskForCondition, usesMaskForGaps);
			}
		}
		if (usesMaskForCondition || usesMaskForGaps || !GetLegalizationCost(type).type.IsVector)
			return Basic();

		if (!element.IsInteger)
			element = type.mContext.GetInt((int)mLayout.SizeInBits(element));
		let part = TypeOf(FixedVector(element, CountOf(type) / factor));
		if (!part.IsSimple)
			return Basic();
		let memoryCost = GetMemoryOpCost(opcode, type, alignment, addressSpace, kind);
		int? cost = null;
		if (opcode == .Load)
		{
			if (Has(.AVX2))
				cost = Find(cLoadAVX2, factor, part);
			if ((cost == null) && Has(.SSSE3))
				cost = Find(cLoadSSSE3, factor, part);
			if ((cost == null) && Has(.SSE2))
				cost = Find(cLoadSSE2, factor, part);
			// The table assumes that all members are there.
			if (cost != null)
				return memoryCost + (indices.Length * cost.Value + factor - 1) / factor;
		}
		else
		{
			if (Has(.AVX2))
				cost = Find(cStoreAVX2, factor, part);
			if ((cost == null) && Has(.SSE2))
				cost = Find(cStoreSSE2, factor, part);
			if (cost != null)
				return memoryCost + cost.Value;
		}
		return Basic();
	}

	InstructionCost InterleavedCostAVX512(Opcode opcode, IRType type, int factor, Span<int> indices, uint64 alignment, int addressSpace, TargetCostKind kind,
		bool usesMaskForCondition, bool usesMaskForGaps)
	{
		let legal = GetLegalizationCost(type).type;
		let legalSize = (legal.Bits + 7) / 8;
		let numMemoryOps = ((int)mLayout.StoreSize(type) + legalSize - 1) / legalSize;
		let single = FixedVector(type.ElementType, legal.Count);
		let isMasked = usesMaskForCondition || usesMaskForGaps;
		let memoryCost = isMasked ? MaskedLoadStoreCost(opcode, single, alignment, addressSpace, kind) :
			GetMemoryOpCost(opcode, single, alignment, addressSpace, kind);
		let total = CountOf(type);
		let count = total / factor;
		let part = TypeOf(FixedVector(type.ElementType.IsPointer ? type.mContext.GetInt((int)mLayout.SizeInBits(type.ElementType)) : type.ElementType, count));

		InstructionCost maskCost = 0;
		if (isMasked)
		{
			var demanded = APInt.Zero(total);
			for (let index in indices)
			{
				for (int i < count)
					demanded.SetBit(index + i * factor);
			}
			let bit = type.mContext.Int1Type;
			maskCost = GetReplicationShuffleCost(bit, factor, count, kind, usesMaskForGaps ? demanded : APInt.AllOnes(total));
			if (usesMaskForGaps)
				maskCost += GetArithmeticInstrCost(.And, FixedVector(bit, total), kind);
		}

		if (opcode == .Load)
		{
			if (let cost = Find(cLoadAVX512, factor, part))
				return maskCost + numMemoryOps * memoryCost + cost;
			let shuffleKind = (numMemoryOps > 1) ? ShuffleKind.PermuteTwoSrc : ShuffleKind.PermuteSingleSrc;
			let shuffleCost = GetShuffleCost(shuffleKind, single, single, default, kind, 0, null);
			let numLoads = indices.IsEmpty ? factor : indices.Length;
			let numResults = GetLegalizationCost(FixedVector(type.ElementType, count)).cost * numLoads;
			// With one result half of the loads can be folded into the shuffles.
			let numUnfolded = (isMasked || (numResults > 1)) ? numMemoryOps : numMemoryOps / 2;
			let shufflesPerResult = Math.Max(1, numMemoryOps - 1);
			// vpermt2 overwrites one of its sources.
			let numMoves = ((numResults > 1) && (shuffleKind == .PermuteTwoSrc)) ? numResults * shufflesPerResult / 2 : 0;
			return numResults * shufflesPerResult * shuffleCost + maskCost + numUnfolded * memoryCost + numMoves;
		}

		if (let cost = Find(cStoreAVX512, factor, part))
			return maskCost + numMemoryOps * memoryCost + cost;
		let shuffleCost = GetShuffleCost(.PermuteTwoSrc, single, single, default, kind, 0, null);
		let shufflesPerStore = factor - 1;
		return maskCost + numMemoryOps * (memoryCost + shufflesPerStore * shuffleCost) + numMemoryOps * shufflesPerStore / 2;
	}
}
