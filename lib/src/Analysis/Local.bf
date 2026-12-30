// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Analysis/Local.cpp
using System;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using static BeefLLVM.IR.GepTypes;

namespace BeefLLVM.Analysis;

static class GEPOffsets
{
	/// Computes the offset that a GEP adds to its pointer. The no-wrap flags of the GEP carry over to
	/// the arithmetic unless noAssumptions is set.
	public static Value Emit(FoldingBuilder builder, DataLayout layout, User gep, bool noAssumptions = false)
	{
		let indexType = layout.GetIndexType(gep.mType);
		let elementCount = indexType.ElementCount;
		Value result = null;

		// nusw implies nsw for the offset arithmetic.
		let nsw = gep.GEPFlags.HasNoUnsignedSignedWrap && !noAssumptions;
		let nuw = gep.GEPFlags.HasNoUnsignedWrap && !noAssumptions;
		void AddOffset(Value offset)
		{
			result = (result == null) ? offset : builder.CreateAdd(result, offset, scope $"{gep.Name}.offs", nuw, nsw);
		}

		var step = GepTypeBegin(gep);
		for (int i = 1; i < gep.NumOperands; i++)
		{
			defer { step.Next(); }
			var index = gep.GetOperand(i);
			if (let constant = index as Constant)
			{
				if (constant.IsZeroValue)
					continue;

				// Handle a struct index, which adds its field offset to the pointer.
				if (step.IsStruct)
				{
					let field = (int)constant.UniqueInteger.ZExtValue;
					let size = layout.GetStructLayout(step.StructType).mOffsets[field];
					if (size != 0)
						AddOffset(ConstantInt.Get(indexType, size));
					continue;
				}
			}

			// Splat the index if needed.
			if (indexType.IsVector && !index.mType.IsVector)
				index = builder.CreateVectorSplat(elementCount, index);

			// Convert to correct type.
			if (index.mType != indexType)
				index = builder.CreateIntCast(index, indexType, true, scope $"{index.Name}.c");
			let size = step.GetSequentialElementStride(layout);
			if (size.IsScalable || (size.KnownMinValue != 1))
			{
				var scale = builder.CreateTypeSize(indexType.ScalarType, size.mSize, size.mScalable);
				if (indexType.IsVector)
					scale = builder.CreateVectorSplat(elementCount, scale);
				// We'll let instcombine(mul) convert this to a shl if possible.
				index = builder.CreateMul(index, scale, scope $"{gep.Name}.idx", nuw, nsw);
			}
			AddOffset(index);
		}
		return result ?? Constant.NullValue(indexType);
	}
}
