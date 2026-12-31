// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/ExpandReductions.cpp and of the reductions in llvm/lib/Transforms/Utils/LoopUtils.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;
using BeefLLVM.Support;
using static BeefLLVM.IR.InstCast;

namespace BeefLLVM.CodeGen;

/// Expands reduction intrinsics into shuffle sequences if the target wants to.
class ExpandReductionsPass : FunctionPass
{
	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses) =>
		Run(func, analyses.Get<TargetTransformInfo>(func)) ? PreservedAnalyses.None() : PreservedAnalyses.All();

	/// The instruction that reduces two elements. Compares stand for minima and maxima.
	public static Opcode GetArithmeticReductionInstruction(IntrinsicID id)
	{
		switch (id)
		{
		case .VectorReduceFadd: return .FAdd;
		case .VectorReduceFmul: return .FMul;
		case .VectorReduceAdd: return .Add;
		case .VectorReduceMul: return .Mul;
		case .VectorReduceAnd: return .And;
		case .VectorReduceOr: return .Or;
		case .VectorReduceXor: return .Xor;
		case .VectorReduceSmax, .VectorReduceSmin, .VectorReduceUmax, .VectorReduceUmin: return .ICmp;
		case .VectorReduceFmax, .VectorReduceFmin: return .FCmp;
		default: Runtime.FatalError("Unexpected ID");
		}
	}

	static Value CreateMinMaxOp(FoldingBuilder builder, IntrinsicID id, Value left, Value right)
	{
		IntrinsicID scalar;
		switch (id)
		{
		case .VectorReduceSmax: scalar = .Smax;
		case .VectorReduceSmin: scalar = .Smin;
		case .VectorReduceUmax: scalar = .Umax;
		case .VectorReduceUmin: scalar = .Umin;
		default:
			CmpPredicate predicate = (id == .VectorReduceFmin) ? CmpPredicate.OLT : CmpPredicate.OGT;
			let compare = builder.CreateCmp(predicate, left, right, "rdx.minmax.cmp");
			return builder.CreateSelect(compare, left, right, "rdx.minmax.select");
		}
		return builder.CreateIntrinsic(scalar, scope IRType[](left.mType), scope Value[](left, right), .(), "rdx.minmax");
	}

	static Value CreateReductionOp(FoldingBuilder builder, IntrinsicID id, Value left, Value right)
	{
		let opcode = GetArithmeticReductionInstruction(id);
		if ((opcode == .ICmp) || (opcode == .FCmp))
			return CreateMinMaxOp(builder, id, left, right);
		return builder.CreateBinOp(opcode, left, right, "bin.rdx");
	}

	/// Generates an ordered reduction.
	static Value GetOrderedReduction(FoldingBuilder builder, IntrinsicID id, Value acc, Value source)
	{
		// Extract and apply reduction ops in ascending order:
		// e.g. ((((Acc + Scl[0]) + Scl[1]) + Scl[2]) + ) ... + Scl[VF-1]
		var result = acc;
		for (int i < source.mType.MinNumElements)
			result = CreateReductionOp(builder, id, result, builder.CreateExtractElement(source, builder.GetInt32((uint64)i)));
		return result;
	}

	/// Generates a log2 shuffle reduction: each round moves the upper half of the vector to the lower half.
	static Value GetShuffleReduction(FoldingBuilder builder, IntrinsicID id, Value source)
	{
		int count = source.mType.MinNumElements;
		let mask = scope List<int32>();
		mask.Resize(count);
		var vector = source;
		for (int i = count; i != 1; i >>= 1)
		{
			for (int j < count)
				mask[j] = (j < i / 2) ? (int32)(i / 2 + j) : -1;
			let shuffle = builder.CreateShuffleVector(vector, mask, "rdx.shuf");
			vector = CreateReductionOp(builder, id, vector, shuffle);
		}
		// The result is in the first element of the vector.
		return builder.CreateExtractElement(vector, builder.GetInt32(0));
	}

	/// Returns null for what is left to the target.
	static Value Expand(CallBase call, FoldingBuilder builder)
	{
		let id = call.IntrinsicID;
		let isOrdered = (id == .VectorReduceFadd) || (id == .VectorReduceFmul);
		let vector = call.GetOperand(isOrdered ? 1 : 0);
		let count = vector.mType.MinNumElements;
		let isPowerOf2 = MathExtras.IsPowerOf2((uint64)count);
		// Scalable vectors have no known number of shuffles. Targets do not ask for them.
		if (vector.mType.IsScalableVector)
			CodeGenError.Fatal(scope $"expansion of {call.CalledFunction.Name}");
		switch (id)
		{
		case .VectorReduceFadd, .VectorReduceFmul:
			// FMFs must be attached to the call, otherwise it's an ordered reduction
			// and it can't be handled by generating a shuffle sequence.
			let acc = call.GetOperand(0);
			if (!call.mFlags.HasFlag(.Reassoc))
				return GetOrderedReduction(builder, id, acc, vector);
			if (!isPowerOf2)
				return null;
			let reduced = GetShuffleReduction(builder, id, vector);
			return builder.CreateBinOp(GetArithmeticReductionInstruction(id), acc, reduced, "bin.rdx");
		case .VectorReduceAnd, .VectorReduceOr:
			// Canonicalize logical or/and reductions:
			// Or reduction for i1 is represented as:
			// %val = bitcast <ReduxWidth x i1> to iReduxWidth
			// %res = cmp ne iReduxWidth %val, 0
			// And reduction for i1 is represented as:
			// %val = bitcast <ReduxWidth x i1> to iReduxWidth
			// %res = cmp eq iReduxWidth %val, 11111
			if (!isPowerOf2)
				return null;
			if (vector.mType.ElementType == builder.mContext.Int1Type)
			{
				let bits = builder.CreateBitCast(vector, builder.mContext.GetInt(count));
				if (id == .VectorReduceAnd)
					return builder.CreateICmpEQ(bits, Constant.AllOnesValue(bits.mType));
				return builder.CreateIsNotNull(bits);
			}
			return GetShuffleReduction(builder, id, vector);
		case .VectorReduceFmax, .VectorReduceFmin:
			// We require "nnan" to use a shuffle reduction; "nsz" is implied by the
			// semantics of the reduction.
			return (isPowerOf2 && call.mFlags.HasFlag(.NoNaNs)) ? GetShuffleReduction(builder, id, vector) : null;
		default:
			return isPowerOf2 ? GetShuffleReduction(builder, id, vector) : null;
		}
	}

	public static bool Run(IRFunction func, TargetTransformInfo target)
	{
		let work = scope List<CallBase>();
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				switch (inst.IntrinsicID)
				{
				case .VectorReduceFadd, .VectorReduceFmul, .VectorReduceAdd, .VectorReduceMul, .VectorReduceAnd, .VectorReduceOr, .VectorReduceXor,
					.VectorReduceSmax, .VectorReduceSmin, .VectorReduceUmax, .VectorReduceUmin, .VectorReduceFmax, .VectorReduceFmin:
					if (target.ShouldExpandReduction((CallBase)inst))
						work.Add((CallBase)inst);
				default:
				}
			}
		}
		bool changed = false;
		for (let call in work)
		{
			let builder = scope FoldingBuilder(call);
			builder.mFastMath = IsFPMathOperator(call) ? (call.mFlags & .FastMath) : .None;
			let result = Expand(call, builder);
			if (result == null)
				continue;
			call.ReplaceAllUsesWith(result);
			call.EraseFromParent();
			changed = true;
		}
		return changed;
	}
}
