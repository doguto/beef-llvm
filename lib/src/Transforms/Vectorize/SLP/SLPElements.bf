// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Vectorize/SLPVectorizer.cpp: costs and instructions for elements that may be vectors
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

extension SLPBase
{
	/// Returns the cost of the shuffle instructions with the given kind, vector type and optional mask. Adds SLP-specifc cost estimation for
	/// insert subvector pattern.
	public InstructionCost ShuffleCost(ShuffleKind shuffle, IRType type, Span<int32> mask = default, TargetCostKind kind = .RecipThroughput, int index = 0,
		IRType subType = null, Span<Value> operands = default)
	{
		var index;
		let to = mask.IsEmpty ? type : type.mContext.GetVector(type.ScalarType, (.)mask.Length);
		if (shuffle == .PermuteTwoSrc)
		{
			let count = GetNumElements(type);
			int subCount = 0;
			if ((mask.Length > 2) && ShuffleVectorInst.IsInsertSubvectorMask(mask, count, ref subCount, ref index) && (index + subCount > count) &&
				(index + count <= mask.Length))
				return mTarget.GetShuffleCost(.InsertSubvector, to, type, mask, .RecipThroughput, index, type);
		}
		return mTarget.GetShuffleCost(shuffle, to, type, mask, kind, index, subType, operands);
	}

	/// Like TargetTransformInfo.GetScalarizationOverhead, but if the scalar type is a vector, a vector will be inserted or extracted instead.
	public InstructionCost ScalarizationOverhead(IRType scalarType, IRType type, APInt demanded, bool isInsert, bool isExtract, TargetCostKind kind,
		bool isForPoisonSource = true)
	{
		if (scalarType.IsFixedVector)
		{
			let count = GetNumElements(scalarType);
			InstructionCost cost = 0;
			for (int i < demanded.Width)
			{
				if (!demanded[i])
					continue;
				if (isInsert)
					cost += ShuffleCost(.InsertSubvector, type, default, kind, i * count, scalarType);
				if (isExtract)
					cost += ShuffleCost(.ExtractSubvector, type, default, kind, i * count, scalarType);
			}
			return cost;
		}
		if (!isForPoisonSource && isInsert && !isExtract)
			return mTarget.GetInsertionOverhead(type, demanded, kind);
		return mTarget.GetScalarizationOverhead(type, demanded, isInsert, isExtract, kind);
	}

	public InstructionCost ScalarizationOverhead(IRType scalarType, IRType type, BitVector demanded, bool isInsert, bool isExtract, TargetCostKind kind,
		bool isForPoisonSource = true)
	{
		APInt bits = .((.)demanded.Count, 0);
		for (int i < demanded.Count)
		{
			if (demanded[i])
				bits.SetBit((.)i);
		}
		return ScalarizationOverhead(scalarType, type, bits, isInsert, isExtract, kind, isForPoisonSource);
	}

	/// Like TargetTransformInfo.GetVectorInstrCost, but if the scalar type is a vector, a vector will be extracted instead.
	public InstructionCost VectorInstrCost(IRType scalarType, Opcode opcode, IRType type, TargetCostKind kind, int index)
	{
		if ((opcode == .ExtractElement) && scalarType.IsFixedVector)
			return ShuffleCost(.ExtractSubvector, type, default, kind, index * GetNumElements(scalarType), scalarType);
		return mTarget.GetVectorInstrCost(opcode, type, kind, index);
	}

	/// Like TargetTransformInfo.GetExtractWithExtendCost, but if the result is a vector, a vector will be extracted instead.
	public InstructionCost ExtractWithExtendCost(Opcode opcode, IRType to, IRType type, int index, TargetCostKind kind = .RecipThroughput)
	{
		if (to.IsFixedVector)
		{
			let count = GetNumElements(to);
			let subType = GetWidenedType(type.ElementType, count);
			return ShuffleCost(.ExtractSubvector, type, default, kind, index * count, subType) + mTarget.GetCastInstrCost(opcode, to, subType, .None, kind);
		}
		return mTarget.GetExtractWithExtendCost(opcode, to, type, index, kind);
	}

	/// The sum of the costs of the instructions.
	public InstructionCost ScalarsCost(Span<Value> values, TargetCostKind kind)
	{
		InstructionCost cost = 0;
		for (let value in values)
			cost += InstructionCostOf((Instruction)value, kind);
		return cost;
	}

	public InstructionCost InstructionCostOf(Instruction inst, TargetCostKind kind) => mTarget.GetInstructionCost(inst, kind);

	/// Creates subvector insert. Generates shuffle using the generator or using default shuffle.
	public static Value CreateInsertVector(TargetBuilder builder, Value vector, Value value, int index,
		delegate Value(Value, Value, Span<int32>) generator = null)
	{
		if ((vector is PoisonValue) && (value is PoisonValue))
			return vector;
		let subVF = GetNumElements(value.mType);
		// Create shuffle, insertvector requires that index is multiple of the subvector length.
		let vf = GetNumElements(vector.mType);
		let mask = scope List<int32>();
		if (vector is PoisonValue)
		{
			FillMask(mask, vf);
			for (int i < subVF)
				mask[index + i] = (.)i;
			return builder.CreateShuffleVector(value, mask);
		}
		Iota(mask, vf);
		for (int i < subVF)
			mask[index + i] = (.)(vf + i);
		if (generator != null)
			return generator(vector, value, mask);
		// 1. Resize the value to the size of the vector.
		let resizeMask = scope List<int32>();
		FillMask(resizeMask, vf);
		for (int i < subVF)
			resizeMask[i] = (.)i;
		let resized = builder.CreateShuffleVector(value, resizeMask);
		// 2. Insert it into the vector.
		return builder.CreateShuffleVector(vector, resized, mask);
	}

	/// Generates subvector extract using default shuffle.
	public static Value CreateExtractVector(TargetBuilder builder, Value vector, int subVF, int index)
	{
		let mask = scope List<int32>();
		Iota(mask, subVF, index);
		return builder.CreateShuffleVector(vector, mask);
	}
}
