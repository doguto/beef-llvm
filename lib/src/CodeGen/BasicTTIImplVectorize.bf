// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/BasicTTIImpl.h: what the loop vectorizer asks
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension BasicTTIImpl
{
	public override int GetRegUsageForType(IRType type) => Lowering.GetNumRegisters(TypeOf(type));
	public override int GetNumberOfParts(IRType type) => GetLegalizationCost(type).cost;
	public override InstructionCost GetCallInstrCost(IRFunction func, IRType type, Span<IRType> parameters, TargetCostKind kind) => 10;
	public override InstructionCost GetIndexedVectorInstrCostFromEnd(Opcode opcode, IRType type, TargetCostKind kind, int index) =>
		type.IsScalableVector ? GetVectorInstrCost(opcode, type, kind, null) : GetVectorInstrCost(opcode, type, kind, CountOf(type) - 1 - index);

	public override InstructionCost GetOperandsScalarizationOverhead(Span<IRType> types, TargetCostKind kind)
	{
		InstructionCost cost = 0;
		for (let type in types)
		{
			if (type.IsVector)
				cost += ScalarizationOverhead(type, false, true, kind);
		}
		return cost;
	}

	public override InstructionCost GetMinMaxReductionCost(IntrinsicID id, IRType type, InstFlags flags, TargetCostKind kind) =>
		GetMinMaxReductionCost(Intrinsic.Get(id).mName, type, flags, kind);

	public override InstructionCost GetIntrinsicCost(IntrinsicID id, IRType type, Span<Value> arguments, Span<IRType> types, InstFlags flags, CallBase call,
		TargetCostKind kind) => GetIntrinsicCost(scope .(Intrinsic.Get(id).mName, type, types, flags) { mArguments = arguments, mCall = call }, kind);

	public override InstructionCost GetMaskedAccessCost(IntrinsicID id, IRType type, Value pointer, bool hasVariableMask, uint64 alignment, int addressSpace,
		TargetCostKind kind) => GetMemIntrinsicCost(Intrinsic.Get(id).mName, type, pointer, hasVariableMask, alignment, addressSpace, kind);

	public override InstructionCost GetInterleavedMemoryOpCost(Opcode opcode, IRType type, int factor, Span<int> indices, uint64 alignment, int addressSpace,
		TargetCostKind kind, bool usesMaskForCondition = false, bool usesMaskForGaps = false)
	{
		if (type.IsScalableVector)
			return .Invalid;
		let total = CountOf(type);
		let count = total / factor;
		let part = FixedVector(type.ElementType, count);
		let isLoad = opcode == .Load;
		InstructionCost cost = (usesMaskForCondition || usesMaskForGaps) ?
			GetMaskedAccessCost(isLoad ? .MaskedLoad : .MaskedStore, type, null, true, alignment, addressSpace, kind) :
			GetMemoryOpCost(opcode, type, alignment, addressSpace, kind);

		// Some of the instructions for the access may go away if nobody uses what they load.
		let size = (int)mLayout.StoreSize(type);
		let legalSize = (GetLegalizationCost(type).type.Bits + 7) / 8;
		if (cost.IsValid && (size > legalSize))
		{
			let numInsts = (size + legalSize - 1) / legalSize;
			let perInst = (total + numInsts - 1) / numInsts;
			let used = scope HashSet<int>();
			for (let index in indices)
			{
				for (int i < count)
					used.Add((index + i * factor) / perInst);
			}
			cost = (used.Count * cost.mValue + numInsts - 1) / numInsts;
		}

		let allResults = APInt.AllOnes(total);
		var demanded = APInt.Zero(total);
		for (let index in indices)
		{
			for (int i < count)
				demanded.SetBit(index + i * factor);
		}
		// Takes the one vector apart and puts the others together, or the other way round.
		cost += indices.Length * ScalarizationOverhead(part, isLoad, !isLoad, kind);
		cost += GetScalarizationOverhead(type, demanded, !isLoad, isLoad, kind);
		if (!usesMaskForCondition)
			return cost;
		let byte = type.mContext.Int8Type;
		cost += GetReplicationShuffleCost(byte, factor, count, kind, usesMaskForGaps ? demanded : allResults);
		if (usesMaskForGaps)
			cost += GetArithmeticInstrCost(.And, FixedVector(byte, total), kind);
		return cost;
	}
}
