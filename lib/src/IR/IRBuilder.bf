// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/IRBuilder.h (without constant folding)
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace BeefLLVM.IR;

/// Creates instructions at an insertion point.
class IRBuilder
{
	public readonly Context mContext;
	public BasicBlock mBlock;
	/// New instructions go in front of this one, or at the end of the block when null.
	public Instruction mBefore;

	public this(Context context)
	{
		mContext = context;
	}

	public this(Instruction before) : this(before.Context)
	{
		SetInsertPoint(before);
	}

	public void SetInsertPoint(BasicBlock block)
	{
		mBlock = block;
		mBefore = null;
	}

	public void SetInsertPoint(Instruction before)
	{
		mBlock = before.mParent;
		mBefore = before;
	}

	public T Insert<T>(T inst, StringView name = "") where T : Instruction
	{
		mBlock.Insert(inst, mBefore);
		if (!name.IsEmpty && (mBlock.mFunc != null))
			mBlock.mFunc.mSymbols.SetName(inst, name);
		return inst;
	}

	Instruction Simple(Opcode opcode, IRType type, StringView name, params Span<Value> operands) => Insert(new Instruction(opcode, type, params operands), name);

	public Instruction Binary(Opcode opcode, Value lhs, Value rhs, StringView name = "", InstFlags flags = .None)
	{
		let inst = Simple(opcode, lhs.mType, name, lhs, rhs);
		inst.mFlags = flags;
		return inst;
	}

	public Instruction FNeg(Value value, StringView name = "") => Simple(.FNeg, value.mType, name, value);
	public Instruction Freeze(Value value, StringView name = "") => Simple(.Freeze, value.mType, name, value);
	public Instruction Cast(Opcode opcode, Value value, IRType type, StringView name = "") => Simple(opcode, type, name, value);

	public CmpInst Compare(CmpPredicate predicate, Value lhs, Value rhs, StringView name = "") =>
		Insert(new CmpInst(predicate, lhs.mType.WithScalarType(mContext.Int1Type), lhs, rhs), name);

	public Instruction Select(Value condition, Value ifTrue, Value ifFalse, StringView name = "") =>
		Simple(.Select, ifTrue.mType, name, condition, ifTrue, ifFalse);

	public AllocaInst Alloca(IRType type, uint64 align, StringView name = "") =>
		Insert(new AllocaInst(mContext.GetPointer(), type, mContext.GetInt(mContext.Int32Type, 1), align), name);

	public MemoryInst Load(IRType type, Value pointer, uint64 align, StringView name = "") =>
		Insert(new MemoryInst(.Load, type, pointer) { mAlign = align }, name);

	public MemoryInst Store(Value value, Value pointer, uint64 align) =>
		Insert(new MemoryInst(.Store, mContext.VoidType, value, pointer) { mAlign = align });

	public GetElementPtrInst GEP(IRType sourceType, Value pointer, Span<Value> indices, StringView name = "", InstFlags flags = .None)
	{
		let operands = scope List<Value>();
		operands.Add(pointer);
		operands.AddRange(indices);
		let inst = new GetElementPtrInst(mContext.GetGEPType(pointer, operands), sourceType, params operands);
		inst.mFlags = flags;
		return Insert(inst, name);
	}

	public Instruction ExtractElement(Value vector, Value index, StringView name = "") =>
		Simple(.ExtractElement, vector.mType.ElementType, name, vector, index);

	public Instruction InsertElement(Value vector, Value element, Value index, StringView name = "") =>
		Simple(.InsertElement, vector.mType, name, vector, element, index);

	public ShuffleVectorInst Shuffle(Value a, Value b, Span<int32> mask, StringView name = "") =>
		Insert(new ShuffleVectorInst(mContext.GetVector(a.mType.ElementType, (uint64)mask.Length, a.mType.IsScalableVector), a, b, mask), name);

	public ValueIndexInst ExtractValue(Value aggregate, Span<uint32> indices, StringView name = "") =>
		Insert(new ValueIndexInst(.ExtractValue, ValueIndexInst.GetIndexedType(aggregate.mType, indices), indices, aggregate), name);

	public ValueIndexInst InsertValue(Value aggregate, Value element, Span<uint32> indices, StringView name = "") =>
		Insert(new ValueIndexInst(.InsertValue, aggregate.mType, indices, aggregate, element), name);

	public PHINode Phi(IRType type, StringView name = "") => Insert(new PHINode(type), name);

	public CallBase Call(IRFunction func, Span<Value> args, StringView name = "") => Call(func.mValueType, func, args, name);

	public CallBase Call(IRType functionType, Value callee, Span<Value> args, StringView name = "") =>
		Insert(new CallBase(.Call, functionType, callee, args), name);

	public CallBase Invoke(IRType functionType, Value callee, Span<Value> args, BasicBlock normal, BasicBlock unwind, StringView name = "")
	{
		let inst = new CallBase(.Invoke, functionType, callee, args);
		inst.AddDestinations(normal, unwind);
		return Insert(inst, name);
	}

	public Instruction Br(BasicBlock target) => Simple(.Br, mContext.VoidType, "", target);
	public Instruction CondBr(Value condition, BasicBlock ifTrue, BasicBlock ifFalse) =>
		Simple(.Br, mContext.VoidType, "", condition, ifTrue, ifFalse);

	/// Cases are added with AddOperand: a constant, then its block.
	public Instruction Switch(Value value, BasicBlock defaultBlock) => Simple(.Switch, mContext.VoidType, "", value, defaultBlock);

	public Instruction Ret(Value value = null) =>
		(value != null) ? Simple(.Ret, mContext.VoidType, "", value) : Simple(.Ret, mContext.VoidType, "");

	public Instruction Unreachable() => Simple(.Unreachable, mContext.VoidType, "");
}
