// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Analysis/TargetFolder.h
using System;
using BeefLLVM.IR;

namespace BeefLLVM.Analysis;

/// A builder that uses the data layout to fold constants.
class TargetBuilder : FoldingBuilder
{
	protected DataLayout mLayout;

	public this(Context context, DataLayout layout) : base(context)
	{
		mLayout = layout;
	}

	protected override Constant FoldExpression(Constant constant) => ConstantFolding.ConstantFoldConstant(constant, mLayout);

	protected override Constant FoldBinary(Opcode opcode, Constant a, Constant b, InstFlags flags) =>
		((opcode == .Add) || (opcode == .Sub) || (opcode == .Xor)) ? FoldExpression(ConstantFold.GetBinary(opcode, a, b, flags)) :
			ConstantFolding.ConstantFoldBinaryOpOperands(opcode, a, b, mLayout);

	protected override Constant FoldCompare(CmpPredicate predicate, Constant a, Constant b) =>
		ConstantFolding.ConstantFoldCompareInstOperands(predicate, a, b, mLayout);

	protected override Constant FoldCast(Opcode opcode, Constant value, IRType type) =>
		ConstantFolding.ConstantFoldCastOperand(opcode, value, type, mLayout);

	protected override Constant FoldIntrinsic(IntrinsicID id, Constant a, Constant b, IRType type) =>
		ConstantFolding.ConstantFoldBinaryIntrinsic(id, a, b, type, null);
}
