// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/Analysis/InstSimplifyFolder.h
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Utils;

/// A builder that makes no instruction for what is known to have a simpler value.
class SimplifyBuilder : TargetBuilder
{
	SimplifyQuery Query => .(mLayout);

	public this(Context context, DataLayout layout) : base(context, layout) {}

	public new Value Binary(Opcode opcode, Value a, Value b, StringView name = default, InstFlags flags = .None)
	{
		Value simple;
		switch (opcode)
		{
		case .Add: simple = InstructionSimplify.SimplifyAddInst(a, b, flags.HasFlag(.NSW), flags.HasFlag(.NUW), Query);
		case .Sub: simple = InstructionSimplify.SimplifySubInst(a, b, flags.HasFlag(.NSW), flags.HasFlag(.NUW), Query);
		case .Mul: simple = InstructionSimplify.SimplifyMulInst(a, b, flags.HasFlag(.NSW), flags.HasFlag(.NUW), Query);
		default: simple = InstructionSimplify.SimplifyBinOp(opcode, a, b, Query);
		}
		return simple ?? base.Binary(opcode, a, b, name, flags);
	}

	public new Value Compare(CmpPredicate predicate, Value a, Value b, StringView name = default) =>
		InstructionSimplify.SimplifyCmpInst(.(predicate), a, b, Query) ?? base.Compare(predicate, a, b, name);

	public new Value Cast(Opcode opcode, Value value, IRType type, StringView name = default, InstFlags flags = .None)
	{
		if (value.mType == type)
			return value;
		return InstructionSimplify.SimplifyCastInst(opcode, value, type, Query) ?? base.Cast(opcode, value, type, name, flags);
	}

	public new Value Select(Value condition, Value ifTrue, Value ifFalse, StringView name = default, Instruction metadataFrom = null) =>
		InstructionSimplify.SimplifySelectInst(condition, ifTrue, ifFalse, Query) ?? base.Select(condition, ifTrue, ifFalse, name, metadataFrom);

	public new Value PtrAdd(Value pointer, Value offset, StringView name = default, InstFlags flags = .None)
	{
		var index = offset;
		return InstructionSimplify.SimplifyGEPInst(mContext.Int8Type, pointer, .(&index, 1), .(flags), Query) ??
			base.PtrAdd(pointer, offset, name, flags);
	}
}

/// The same for all operations and under the names of upstream's IRBuilder. As upstream, flags do not matter for binary operations.
class InstSimplifyBuilder : TargetBuilder
{
	SimplifyQuery Query => .(mLayout);

	public this(Context context, DataLayout layout) : base(context, layout) {}

	public override Value Binary(Opcode opcode, Value a, Value b, StringView name = default, InstFlags flags = .None) =>
		InstructionSimplify.SimplifyBinOp(opcode, a, b, Query) ?? base.Binary(opcode, a, b, name, flags);

	public override Value Compare(CmpPredicate predicate, Value a, Value b, StringView name = default) =>
		InstructionSimplify.SimplifyCmpInst(.(predicate), a, b, Query) ?? base.Compare(predicate, a, b, name);

	public override Value Cast(Opcode opcode, Value value, IRType type, StringView name = default, InstFlags flags = .None)
	{
		if (value.mType == type)
			return value;
		return InstructionSimplify.SimplifyCastInst(opcode, value, type, Query) ?? base.Cast(opcode, value, type, name, flags);
	}

	public override Value Select(Value condition, Value ifTrue, Value ifFalse, StringView name = default, Instruction metadataFrom = null) =>
		InstructionSimplify.SimplifySelectInst(condition, ifTrue, ifFalse, Query) ?? base.Select(condition, ifTrue, ifFalse, name, metadataFrom);

	public override Value GEP(IRType sourceType, Value pointer, Span<Value> indices, StringView name = default, InstFlags flags = .None) =>
		InstructionSimplify.SimplifyGEPInst(sourceType, pointer, indices, .(flags), Query) ?? base.GEP(sourceType, pointer, indices, name, flags);

	public override Value ExtractElement(Value vector, Value index, StringView name = default) =>
		InstructionSimplify.SimplifyExtractElementInst(vector, index, Query) ?? base.ExtractElement(vector, index, name);

	public override Value InsertElement(Value vector, Value element, Value index, StringView name = default) =>
		InstructionSimplify.SimplifyInsertElementInst(vector, element, index, Query) ?? base.InsertElement(vector, element, index, name);

	public override Value Shuffle(Value a, Value b, Span<int32> mask, StringView name = default)
	{
		let second = b ?? mContext.GetPoison(a.mType);
		let type = mContext.GetVector(a.mType.ElementType, (uint64)mask.Length, a.mType.IsScalableVector);
		return InstructionSimplify.SimplifyShuffleVectorInst(a, second, mask, type, Query) ?? base.Shuffle(a, second, mask, name);
	}
}
