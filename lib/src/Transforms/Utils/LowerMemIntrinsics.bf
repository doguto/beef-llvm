// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/LowerMemIntrinsics.cpp
using System;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Transforms.Utils;

/// Lowers memcpy and memset intrinsics that become no library call to loops that go byte by byte. Wider steps
/// (getMemcpyLoopLoweringType) and memmove are for targets without library calls, which nothing here asks for.
static class LowerMemIntrinsics
{
	/// Inserts this in front of the intrinsic, and returns what the loop's instructions come in front of:
	///   if (length != 0)
	///     do { index += 1; } while (index < length);
	static Instruction InsertLoopExpansion(Instruction insertBefore, Value length, StringView prefix, out PHINode index)
	{
		let preLoop = insertBefore.mParent;
		let postLoop = BasicBlockUtils.SplitBasicBlock(insertBefore, scope $"{prefix}-post-expansion");
		let func = preLoop.mFunc;
		let preLoopBuilder = scope FoldingBuilder(preLoop.Terminator);
		// We can make a conditional branch unconditional if we know that the
		// MainLoop must be executed at least once.
		let constantLength = length as ConstantInt;
		let mustTakeLoop = (constantLength != null) && !constantLength.mValue.IsZero;

		let loop = new BasicBlock(func.Context);
		func.Insert(loop, postLoop);
		loop.SetName(scope $"{prefix}-expansion-main-body");
		let builder = scope FoldingBuilder(func.Context);
		builder.SetInsertPoint(loop);
		index = builder.CreatePHI(length.mType, 2, "loop-index");
		index.AddIncoming(ConstantInt.Get(length.mType, 0), preLoop);
		let newIndex = (Instruction)builder.CreateAdd(index, ConstantInt.Get(length.mType, 1));
		index.AddIncoming(newIndex, loop);

		// There is no need for a residual loop after the main loop. We do however
		// need to patch up the control flow by creating the terminators for the
		// preloop block and the main loop.
		let oldTerminator = preLoop.Terminator;
		if (mustTakeLoop)
			preLoopBuilder.CreateBr(loop);
		else
			preLoopBuilder.CreateCondBr(preLoopBuilder.CreateICmpNE(length, ConstantInt.Get(length.mType, 0)), loop, postLoop);
		oldTerminator.EraseFromParent();
		// Stay in the MainLoop until we have handled all the LoopUnits.
		builder.CreateCondBr(builder.CreateICmpULT(newIndex, length), loop, postLoop);
		return newIndex;
	}

	/// The source and the destination may be the same.
	public static void ExpandMemCpyAsLoop(CallBase call)
	{
		let dest = call.GetOperand(0), source = call.GetOperand(1);
		let isVolatile = !((ConstantInt)call.GetOperand(3)).mValue.IsZero;
		let byteType = call.Context.Int8Type;
		let position = InsertLoopExpansion(call, call.GetOperand(2), "dynamic-memcpy", let index);
		let builder = scope FoldingBuilder(position);
		let sourceAddress = builder.CreateInBoundsGEP(byteType, source, scope Value[](index));
		let load = builder.CreateAlignedLoad(byteType, sourceAddress, 1, isVolatile);
		let destAddress = builder.CreateInBoundsGEP(byteType, dest, scope Value[](index));
		builder.CreateAlignedStore(load, destAddress, 1, isVolatile);
	}

	/// Of memset, and of memset.pattern, whose length counts patterns.
	public static void ExpandMemSetAsLoop(CallBase call)
	{
		let dest = call.GetOperand(0), value = call.GetOperand(1), length = call.GetOperand(2);
		let isVolatile = !((ConstantInt)call.GetOperand(3)).mValue.IsZero;
		let original = call.mParent;
		let func = original.mFunc;
		let next = BasicBlockUtils.SplitBasicBlock(call, "split");
		let loop = new BasicBlock(func.Context);
		func.Insert(loop, next);
		loop.SetName("loadstoreloop");

		let zero = ConstantInt.Get(length.mType, 0);
		let oldTerminator = original.Terminator;
		let builder = scope FoldingBuilder(oldTerminator);
		builder.CreateCondBr(builder.CreateICmpEQ(zero, length), next, loop);
		oldTerminator.EraseFromParent();

		let partSize = func.DataLayout.StoreSize(value.mType);
		let align = Math.Max(call.GetGivenParamAlign(0), 1);
		let loopBuilder = scope FoldingBuilder(func.Context);
		loopBuilder.SetInsertPoint(loop);
		let index = loopBuilder.CreatePHI(length.mType);
		index.AddIncoming(zero, original);
		loopBuilder.CreateAlignedStore(value, loopBuilder.CreateInBoundsGEP(value.mType, dest, scope Value[](index)),
			MathExtras.MinAlign(align, partSize), isVolatile);
		let newIndex = loopBuilder.CreateAdd(index, ConstantInt.Get(length.mType, 1));
		index.AddIncoming(newIndex, loop);
		loopBuilder.CreateCondBr(loopBuilder.CreateICmpULT(newIndex, length), loop, next);
	}
}
