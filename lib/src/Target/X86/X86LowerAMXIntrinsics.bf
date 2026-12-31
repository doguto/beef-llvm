// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86LowerAMXIntrinsics.cpp
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.Transforms.Utils;

namespace BeefLLVM.Target;

/// Turns operations on tiles into loops over their elements, for processors without tiles. The tiles are vectors of 256 32-bit integers, and the instructions
/// between them and the tiles are bitcasts, as front ends make them without optimization.
class X86LowerAMXIntrinsics
{
	/// The option -enable-x86-scalar-amx.
	public static bool sIsEnabled;

	readonly IRFunction mFunc;
	readonly Context mContext;
	readonly IRType mVectorType;

	this(IRFunction func)
	{
		mFunc = func;
		mContext = func.Context;
		mVectorType = mContext.GetVector(mContext.Int32Type, 256);
	}

	/// Only for functions that are not optimized.
	public static bool Run(IRFunction func, bool isOptimized) =>
		sIsEnabled && (!isOptimized || func.HasFnAttribute(.OptimizeNone)) && scope X86LowerAMXIntrinsics(func).Run();

	bool Run()
	{
		let calls = scope List<CallBase>();
		let visited = scope HashSet<BasicBlock>();
		let stack = scope List<BasicBlock>();
		stack.Add(mFunc.mFirst);
		while (!stack.IsEmpty)
		{
			let block = stack.PopBack();
			if (!visited.Add(block))
				continue;
			for (var inst = block.mFirst; inst != null; inst = inst.mNext)
			{
				switch (inst.IntrinsicID)
				{
				case .X86TdpbssdInternal, .X86TdpbsudInternal, .X86TdpbusdInternal, .X86TdpbuudInternal, .X86Tdpbf16psInternal, .X86Tileloadd64Internal,
					.X86Tilestored64Internal, .X86TilezeroInternal:
					calls.Add((CallBase)inst);
				default:
				}
			}
			let start = stack.Count;
			for (let successor in block.GetSuccessors(.. scope .()))
				stack.Insert(start, successor);
		}
		for (let call in calls)
		{
			Value result = null;
			switch (call.IntrinsicID)
			{
			case .X86Tileloadd64Internal, .X86Tilestored64Internal: result = LowerLoadStore(call);
			case .X86TilezeroInternal: result = mContext.GetNull(mVectorType);
			default: result = LowerDotProduct(call);
			}
			if (result != null)
				ReplaceTile(call, result);
			call.EraseFromParent();
		}
		return !calls.IsEmpty;
	}

	/// Users get the vector directly if they cast the tile, or else a new cast.
	void ReplaceTile(CallBase call, Value vector)
	{
		Instruction tile = null;
		if (call.IntrinsicID != .X86TilezeroInternal)
			tile = (Instruction)scope FoldingBuilder(call.mParent.FirstNonPHI).Cast(.BitCast, vector, call.mType);
		var use = call.mUseList;
		while (use != null)
		{
			let user = (Instruction)use.mUser;
			use = use.mNext;
			if (user.mOpcode != .BitCast)
				continue;
			user.ReplaceAllUsesWith(vector);
			user.EraseFromParent();
		}
		if (tile != null)
			call.ReplaceAllUsesWith(tile);
	}

	struct LoopBlocks
	{
		public BasicBlock mHeader;
		public BasicBlock mBody;
		public BasicBlock mLatch;

		public Value Counter => mHeader.mFirst;
	}

	Constant Int16(uint64 value) => mContext.GetInt(mContext.GetInt(16), value);

	/// A loop that runs at least once, from 0 up to the bound.
	LoopBlocks CreateLoop(BasicBlock preheader, BasicBlock exit, Value bound, StringView name)
	{
		LoopBlocks loop;
		BasicBlock Create(StringView part)
		{
			let block = new BasicBlock(mContext);
			mFunc.Insert(block, exit);
			mFunc.mSymbols.SetName(block, scope $"{name}.{part}");
			return block;
		}
		loop.mHeader = Create("header");
		loop.mBody = Create("body");
		loop.mLatch = Create("latch");
		let builder = scope FoldingBuilder(mContext);
		builder.SetInsertPoint(loop.mHeader);
		let counter = builder.Phi(Int16(0).mType, scope $"{name}.iv");
		builder.Br(loop.mBody);
		counter.AddIncoming(Int16(0), preheader);
		builder.SetInsertPoint(loop.mBody);
		builder.Br(loop.mLatch);
		builder.SetInsertPoint(loop.mLatch);
		let next = builder.Binary(.Add, counter, Int16(1), scope $"{name}.step");
		builder.CondBr(builder.Compare(.INE, next, bound, scope $"{name}.cond"), loop.mHeader, exit);
		counter.AddIncoming(next, loop.mLatch);
		preheader.Terminator.SetOperand(0, loop.mHeader);
		return loop;
	}

	/// The place of an element in the vector.
	Value Index(FoldingBuilder builder, Value row, Value col) => builder.Binary(.Add, builder.Binary(.Mul, row, Int16(16)), col);

	/// Everything before the call, which ends with a jump to the new block with the call.
	(BasicBlock start, BasicBlock end) Split(CallBase call)
	{
		let start = call.mParent;
		return (start, BasicBlockUtils.SplitBlock(start, call, null, null, "continue"));
	}

	/// Returns the vector for a load, and null for a store.
	Value LowerLoadStore(CallBase call)
	{
		let isLoad = call.IntrinsicID == .X86Tileloadd64Internal;
		let int64 = mContext.Int64Type;
		let builder = scope FoldingBuilder(call);
		let cols = builder.Binary(.LShr, call.GetOperand(1), Int16(2));
		let stride = builder.Binary(.LShr, call.GetOperand(3), mContext.GetInt(int64, 2));
		let (start, end) = Split(call);
		let name = isLoad ? "tileload" : "tilestore";
		let rowLoop = CreateLoop(start, end, call.GetOperand(0), scope $"{name}.scalarize.rows");
		let colLoop = CreateLoop(rowLoop.mBody, rowLoop.mLatch, cols, scope $"{name}.scalarize.cols");

		let body = colLoop.mBody.Terminator;
		builder.SetInsertPoint(body);
		let row = builder.Cast(.ZExt, rowLoop.Counter, int64);
		let col = builder.Cast(.ZExt, colLoop.Counter, int64);
		let offset = builder.Binary(.Add, builder.Binary(.Mul, row, stride), col);
		let pointer = builder.GEP(mContext.Int32Type, call.GetOperand(2), scope Value[](offset));
		let index = Index(builder, rowLoop.Counter, colLoop.Counter);
		if (!isLoad)
		{
			builder.Store(builder.ExtractElement(GetVector(call.GetOperand(4)), index), pointer, 4);
			return null;
		}
		builder.SetInsertPoint(rowLoop.mHeader.Terminator);
		let rowPHI = builder.Phi(mVectorType, "vec.phi.row");
		rowPHI.AddIncoming(mContext.GetNull(mVectorType), start);
		builder.SetInsertPoint(colLoop.mHeader.Terminator);
		let colPHI = builder.Phi(mVectorType, "vec.phi");
		colPHI.AddIncoming(rowPHI, rowLoop.mBody);
		builder.SetInsertPoint(body);
		let result = builder.InsertElement(colPHI, builder.Load(mContext.Int32Type, pointer, 4), index);
		colPHI.AddIncoming(result, colLoop.mLatch);
		rowPHI.AddIncoming(result, rowLoop.mLatch);
		return result;
	}

	Value GetVector(Value tile)
	{
		let cast = tile as Instruction;
		if ((cast == null) || (cast.mOpcode != .BitCast) || (cast.GetOperand(0).mType != mVectorType))
			CodeGen.CodeGenError.Fatal("scalarizing operations on tiles that are not casts of <256 x i32> is not supported");
		return cast.GetOperand(0);
	}

	/// c + a * b, where the elements of a and b are pairs or quadruples. The result has zeros outside of the shape.
	Value LowerDotProduct(CallBase call)
	{
		let id = call.IntrinsicID;
		StringView name;
		switch (id)
		{
		case .X86TdpbssdInternal: name = "tiledpbssd";
		case .X86TdpbsudInternal: name = "tiledpbsud";
		case .X86TdpbusdInternal: name = "tiledpbusd";
		case .X86TdpbuudInternal: name = "tiledpbuud";
		default: name = "tiledpbf16ps";
		}
		let builder = scope FoldingBuilder(call);
		let cols = builder.Binary(.LShr, call.GetOperand(1), Int16(2));
		let inners = builder.Binary(.LShr, call.GetOperand(2), Int16(2));
		let (start, end) = Split(call);
		let rowLoop = CreateLoop(start, end, call.GetOperand(0), scope $"{name}.scalarize.rows");
		let colLoop = CreateLoop(rowLoop.mBody, rowLoop.mLatch, cols, scope $"{name}.scalarize.cols");
		let innerLoop = CreateLoop(colLoop.mBody, colLoop.mLatch, inners, scope $"{name}.scalarize.inner");
		let row = rowLoop.Counter, col = colLoop.Counter, inner = innerLoop.Counter;
		let c = GetVector(call.GetOperand(3)), a = GetVector(call.GetOperand(4)), b = GetVector(call.GetOperand(5));

		// The sums are in a copy of c, and the result only gets the final ones.
		builder.SetInsertPoint(rowLoop.mHeader.Terminator);
		let rowSums = builder.Phi(mVectorType, "vec.c.phi.row");
		rowSums.AddIncoming(c, start);
		let rowResult = builder.Phi(mVectorType, "vec.d.phi.row");
		rowResult.AddIncoming(mContext.GetNull(mVectorType), start);
		builder.SetInsertPoint(colLoop.mHeader.Terminator);
		let colSums = builder.Phi(mVectorType, "vec.c.phi.col");
		colSums.AddIncoming(rowSums, rowLoop.mBody);
		let colResult = builder.Phi(mVectorType, "vec.d.phi.col");
		colResult.AddIncoming(rowResult, rowLoop.mBody);
		let indexC = Index(builder, row, col);
		builder.SetInsertPoint(innerLoop.mHeader.Terminator);
		let innerSums = builder.Phi(mVectorType, "vec.c.inner.phi");
		innerSums.AddIncoming(colSums, colLoop.mBody);

		builder.SetInsertPoint(innerLoop.mBody.Terminator);
		let indexA = Index(builder, row, inner);
		let indexB = Index(builder, inner, col);
		let old = builder.ExtractElement(innerSums, indexC);
		Value sum;
		if (id != .X86Tdpbf16psInternal)
		{
			let bytes = mContext.GetVector(mContext.GetInt(8), 4), ints = mContext.GetVector(mContext.Int32Type, 4);
			let partA = builder.Cast(.BitCast, builder.ExtractElement(a, indexA), bytes);
			let partB = builder.Cast(.BitCast, builder.ExtractElement(b, indexB), bytes);
			let extendedB = builder.Cast(((id == .X86TdpbssdInternal) || (id == .X86TdpbusdInternal)) ? .SExt : .ZExt, partB, ints);
			let extendedA = builder.Cast(((id == .X86TdpbssdInternal) || (id == .X86TdpbsudInternal)) ? .SExt : .ZExt, partA, ints);
			let added = builder.CallIntrinsic("llvm.vector.reduce.add", scope IRType[](ints), scope Value[](builder.Binary(.Mul, extendedA, extendedB)));
			sum = builder.Binary(.Add, old, added);
		}
		else
		{
			// Each bfloat becomes the upper half of a float.
			let halves = mContext.GetVector(mContext.GetInt(16), 2), floats = mContext.GetVector(mContext.FloatType, 2);
			let oldFloat = builder.Cast(.BitCast, old, mContext.FloatType);
			let partA = builder.Cast(.BitCast, builder.ExtractElement(a, indexA), halves);
			let partB = builder.Cast(.BitCast, builder.ExtractElement(b, indexB), halves);
			let zero = mContext.GetNull(halves);
			let mask = scope int32[](2, 0, 3, 1);
			let floatA = builder.Cast(.BitCast, builder.Shuffle(partA, zero, mask), floats);
			let floatB = builder.Cast(.BitCast, builder.Shuffle(partB, zero, mask), floats);
			let added = builder.CallIntrinsic("llvm.vector.reduce.fadd", scope IRType[](floats),
				scope Value[](oldFloat, builder.Binary(.FMul, floatA, floatB)));
			sum = builder.Cast(.BitCast, added, mContext.Int32Type);
		}
		let sums = builder.InsertElement(innerSums, sum, indexC);
		builder.SetInsertPoint(colLoop.mLatch.Terminator);
		let result = builder.InsertElement(colResult, builder.ExtractElement(sums, indexC), indexC);
		innerSums.AddIncoming(sums, innerLoop.mLatch);
		rowSums.AddIncoming(sums, rowLoop.mLatch);
		colSums.AddIncoming(sums, colLoop.mLatch);
		rowResult.AddIncoming(result, rowLoop.mLatch);
		colResult.AddIncoming(result, colLoop.mLatch);
		return result;
	}
}
