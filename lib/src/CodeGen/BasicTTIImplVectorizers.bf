// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/BasicTTIImpl.h (what the SLP vectorizer asks)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension BasicTTIImpl
{
	public override int GetNumberOfParts(IRType type)
	{
		let (cost, legal) = GetLegalizationCost(type);
		// Try to find actual number of parts for non-power-of-2 elements as ceil(num-of-elements/num-of-subtype-elements).
		if (type.IsVector && !type.IsScalableVector && legal.IsVector && !MathExtras.IsPowerOf2((uint64)CountOf(type)) &&
			(legal.Scalar == TypeOf(type.ElementType)))
			return (CountOf(type) + legal.Count - 1) / legal.Count;
		return cost;
	}

	public override int GetStoreMinimumVF(int factor, IRType memoryElement, IRType valueElement)
	{
		bool IsSupported(int count)
		{
			let type = TypeOf(FixedVector(memoryElement, count / 2));
			if (Lowering.IsOperationLegal(ISD.STORE, type) || Lowering.IsOperationCustom(ISD.STORE, type))
				return true;
			return Lowering.IsTruncStoreLegal(Lowering.GetTypeToTransformTo(type), TypeOf(FixedVector(valueElement, count / 2)));
		}
		var result = factor;
		while ((result > 2) && IsSupported(result))
			result /= 2;
		return result;
	}

	public override InstructionCost GetCallInstrCost(IRFunction func, IRType type, Span<IRType> arguments, TargetCostKind kind) => 10;

	public override InstructionCost GetExtractWithExtendCost(Opcode opcode, IRType to, IRType vector, int index, TargetCostKind kind) =>
		GetVectorInstrCost(.ExtractElement, vector, kind, index) + GetCastInstrCost(opcode, to, vector.ElementType, .None, kind);

	public override InstructionCost GetMinMaxReductionCost(IntrinsicID id, IRType type, InstFlags flags, TargetCostKind kind) =>
		GetMinMaxReductionCost(Intrinsic.Get(id).mName, type, flags, kind);

	public override InstructionCost GetMemIntrinsicInstrCost(IntrinsicID id, IRType type, Value pointer, bool hasVariableMask, uint64 alignment,
		int addressSpace, TargetCostKind kind) =>
		GetMemIntrinsicCost(Intrinsic.Get(id).mName, type, pointer, hasVariableMask, alignment, addressSpace, kind);

	public override InstructionCost GetInsertionOverhead(IRType type, APInt demandedElements, TargetCostKind kind)
	{
		let zero = Constant.NullValue(type);
		InstructionCost cost = 0;
		for (int i < CountOf(type))
		{
			if (demandedElements[i])
				cost += GetVectorInstrCost(.InsertElement, type, kind, i, zero);
		}
		return cost;
	}

	public override InstructionCost GetIntrinsicCostWithLimit(IntrinsicID id, IRType type, Span<IRType> arguments, InstFlags flags, InstructionCost limit,
		TargetCostKind kind, CallBase call = null)
	{
		let operands = scope List<Value>();
		if (call != null)
		{
			for (int i < call.mNumArgs)
				operands.Add(call.GetOperand(i));
		}
		let info = scope IntrinsicCostInfo(Intrinsic.Get(id).mName, type, arguments, flags);
		info.mArguments = operands;
		if ((call != null) && (call.IntrinsicID != .None))
			info.mCall = call;
		if (limit.IsValid)
			info.mScalarizationCost = limit;
		return GetIntrinsicCost(info, kind);
	}
}
