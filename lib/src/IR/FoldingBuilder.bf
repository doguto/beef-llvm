// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/{IRBuilder,ConstantFolder}.h and parts of llvm/lib/IR/IRBuilder.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace BeefLLVM.IR;

/// Creates instructions like upstream's IRBuilder: operations on constants fold, and new instructions take over the
/// current source location. A name that is not given differs from one that is empty: only the latter gets the prefix.
class FoldingBuilder
{
	public readonly Context mContext;
	public BasicBlock mBlock;
	/// New instructions go in front of this one, or at the end of the block when null.
	public Instruction mBefore;
	/// Insert in front of the debug records of mBefore as well.
	public bool mAtHead;
	public MDNode mLocation;
	/// Fast-math flags of floating-point instructions for which no others are given.
	public InstFlags mFastMath;
	/// Never fold: the caller needs instructions.
	public bool mNoFolding;
	/// Told about each new instruction.
	public delegate void(Instruction inst) mOnInsert ~ delete _;
	/// Put in front of every name.
	public String mPrefix = new .() ~ delete _;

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
		mAtHead = false;
	}

	/// Null for before means the end of the block. The source location changes only when there is an instruction.
	public void SetInsertPoint(BasicBlock block, Instruction before, bool atHead = false)
	{
		mBlock = block;
		mBefore = before;
		mAtHead = atHead;
		if (before != null)
			mLocation = before.DebugLoc;
	}

	public void SetInsertPoint(Instruction before, bool atHead = false) => SetInsertPoint(before.mParent, before, atHead);

	public Module Module => mBlock.mFunc.mModule;

	public T Insert<T>(T inst, StringView name = default) where T : Instruction
	{
		mBlock.Insert(inst, mBefore, mAtHead);
		// An instruction that brings a name loses it, as in LLVM.
		if ((name.Ptr != null) || inst.HasName)
			mBlock.mFunc.mSymbols.SetName(inst, (name.Ptr != null) ? scope:: $"{mPrefix}{name}" : "");
		if (mLocation != null)
			inst.DebugLoc = mLocation;
		mOnInsert?.Invoke(inst);
		return inst;
	}

	// Folding. Null when there is no constant for the result.

	protected virtual Constant FoldBinary(Opcode opcode, Constant a, Constant b, InstFlags flags) =>
		((opcode == .Add) || (opcode == .Sub) || (opcode == .Xor)) ? ConstantFold.GetBinary(opcode, a, b, flags) : ConstantFold.FoldBinary(opcode, a, b);

	protected virtual Constant FoldCompare(CmpPredicate predicate, Constant a, Constant b) => ConstantFold.FoldCompare(predicate, a, b);

	protected virtual Constant FoldCast(Opcode opcode, Constant value, IRType type)
	{
		switch (opcode)
		{
		case .Trunc, .PtrToInt, .PtrToAddr, .IntToPtr, .BitCast, .AddrSpaceCast: return ConstantFold.GetCast(opcode, value, type);
		default: return ConstantFold.FoldCast(opcode, value, type);
		}
	}

	protected virtual Constant FoldIntrinsic(IntrinsicID id, Constant a, Constant b, IRType type) => null;

	/// A constant expression made from the operands of an instruction, possibly simpler.
	protected virtual Constant FoldExpression(Constant constant) => constant;

	bool CanFold(Value value) => !mNoFolding && (value is Constant);

	// Constants

	public Constant GetInt(IRType type, uint64 value) => mContext.GetInt(type, value);
	public Constant GetInt32(uint64 value) => mContext.GetInt(mContext.Int32Type, value);
	public Constant GetInt64(uint64 value) => mContext.GetInt(mContext.Int64Type, value);

	// Arithmetic

	public virtual Value Binary(Opcode opcode, Value a, Value b, StringView name = default, InstFlags flags = .None)
	{
		if (CanFold(a) && (b is Constant))
		{
			let folded = FoldBinary(opcode, (.)a, (.)b, flags);
			if (folded != null)
				return folded;
		}
		return Insert(new Instruction(opcode, a.mType, a, b) { mFlags = flags }, name);
	}

	/// With a number as the second operand.
	public Value Binary(Opcode opcode, Value a, uint64 b, StringView name = default, InstFlags flags = .None) =>
		Binary(opcode, a, mContext.GetInt(a.mType, b), name, flags);

	public virtual Value Compare(CmpPredicate predicate, Value a, Value b, StringView name = default)
	{
		if (CanFold(a) && (b is Constant))
		{
			let folded = FoldCompare(predicate, (.)a, (.)b);
			if (folded != null)
				return folded;
		}
		return Insert(new CmpInst(predicate, a.mType.WithScalarType(mContext.Int1Type), a, b), name);
	}

	public virtual Value Cast(Opcode opcode, Value value, IRType type, StringView name = default, InstFlags flags = .None)
	{
		if (value.mType == type)
			return value;
		if (CanFold(value))
		{
			let folded = FoldCast(opcode, (.)value, type);
			if (folded != null)
				return folded;
		}
		return Insert(new Instruction(opcode, type, value) { mFlags = flags }, name);
	}

	public Value PointerCast(Value value, IRType type, StringView name = default) =>
		Cast((value.mType.AddressSpace == type.AddressSpace) ? .BitCast : .AddrSpaceCast, value, type, name);

	/// Branch weights and !unpredictable are taken from metadataFrom.
	public virtual Value Select(Value condition, Value ifTrue, Value ifFalse, StringView name = default, Instruction metadataFrom = null)
	{
		if (CanFold(condition) && (ifTrue is Constant) && (ifFalse is Constant))
		{
			let folded = ConstantFold.FoldSelect((.)condition, (.)ifTrue, (.)ifFalse);
			if (folded != null)
				return folded;
		}
		let select = new Instruction(.Select, ifTrue.mType, condition, ifTrue, ifFalse);
		if (metadataFrom != null)
		{
			for (let kind in MDKind[?](.Prof, .Unpredictable))
				select.SetMetadata((.)kind, metadataFrom.GetMetadata((.)kind));
		}
		return Insert(select, name);
	}

	/// For a select without a counterpart in the source: functions with a profile record that its weights are unknown.
	public Value SelectWithUnknownProfile(Value condition, Value ifTrue, Value ifFalse, StringView passName, StringView name = default)
	{
		let result = Select(condition, ifTrue, ifFalse, name);
		if (let select = result as Instruction)
		{
			if (mBlock.mFunc.HasPositiveEntryCount)
				select.SetMetadata((.)MDKind.Prof, mContext.GetTuple(mContext.GetMDString("unknown"), mContext.GetMDString(passName)));
		}
		return result;
	}

	// Memory

	public MemoryInst Load(IRType type, Value pointer, uint64 align, StringView name = default, bool isVolatile = false) =>
		Insert(new MemoryInst(.Load, type, pointer) { mAlign = align, mFlags = isVolatile ? .Volatile : .None }, name);

	public MemoryInst Store(Value value, Value pointer, uint64 align, bool isVolatile = false) =>
		Insert(new MemoryInst(.Store, mContext.VoidType, value, pointer) { mAlign = align, mFlags = isVolatile ? .Volatile : .None });

	public virtual Value GEP(IRType sourceType, Value pointer, Span<Value> indices, StringView name = default, InstFlags flags = .None)
	{
		let operands = scope List<Value>();
		operands.Add(pointer);
		operands.AddRange(indices);
		let constants = scope List<Constant>();
		for (let operand in operands)
		{
			if (let constant = operand as Constant)
				constants.Add(constant);
		}
		if ((constants.Count == operands.Count) && !sourceType.IsScalable && !mNoFolding)
			return FoldExpression(ConstantFold.GetGEP(sourceType, constants, flags));
		let inst = new GetElementPtrInst(mContext.GetGEPType(pointer, operands), sourceType, params operands);
		inst.mFlags = flags;
		return Insert(inst, name);
	}

	public Value PtrAdd(Value pointer, Value offset, StringView name = default, InstFlags flags = .None) =>
		GEP(mContext.Int8Type, pointer, scope Value[](offset), name, flags);

	// Vectors and aggregates

	public virtual Value ExtractElement(Value vector, Value index, StringView name = default)
	{
		if (CanFold(vector) && (index is Constant))
			return FoldExpression(ConstantFold.GetExtractElement((.)vector, (.)index));
		return Insert(new Instruction(.ExtractElement, vector.mType.ElementType, vector, index), name);
	}

	public virtual Value InsertElement(Value vector, Value element, Value index, StringView name = default)
	{
		if (CanFold(vector) && (element is Constant) && (index is Constant))
			return FoldExpression(ConstantFold.GetInsertElement((.)vector, (.)element, (.)index));
		return Insert(new Instruction(.InsertElement, vector.mType, vector, element, index), name);
	}

	/// Null for b means poison.
	public virtual Value Shuffle(Value a, Value b, Span<int32> mask, StringView name = default)
	{
		let second = b ?? mContext.GetPoison(a.mType);
		if (CanFold(a) && (second is Constant))
			return FoldExpression(ConstantFold.GetShuffleVector((.)a, (.)second, mask));
		let type = mContext.GetVector(a.mType.ElementType, (uint64)mask.Length, a.mType.IsScalableVector);
		return Insert(new ShuffleVectorInst(type, a, second, mask), name);
	}

	public Value VectorSplat(uint64 count, Value value, StringView name)
	{
		let poison = mContext.GetPoison(mContext.GetVector(value.mType, count));
		let inserted = InsertElement(poison, value, GetInt64(0), scope $"{name}.splatinsert");
		let zeros = scope int32[(int)count];
		return Shuffle(inserted, null, zeros, scope $"{name}.splat");
	}

	public Value ExtractValue(Value aggregate, Span<uint32> indices, StringView name = default)
	{
		if (CanFold(aggregate))
		{
			let folded = ConstantFold.FoldExtractValue((.)aggregate, indices);
			if (folded != null)
				return folded;
		}
		return Insert(new ValueIndexInst(.ExtractValue, ValueIndexInst.GetIndexedType(aggregate.mType, indices), indices, aggregate), name);
	}

	public Value InsertValue(Value aggregate, Value element, Span<uint32> indices, StringView name = default)
	{
		if (CanFold(aggregate) && (element is Constant))
		{
			let folded = ConstantFold.FoldInsertValue((.)aggregate, (.)element, indices);
			if (folded != null)
				return folded;
		}
		return Insert(new ValueIndexInst(.InsertValue, aggregate.mType, indices, aggregate, element), name);
	}

	// Other instructions

	public PHINode Phi(IRType type, StringView name = default) => Insert(new PHINode(type), name);

	public CallBase Call(IRFunction func, Span<Value> args, StringView name = default) =>
		Insert(new CallBase(.Call, func.mValueType, func, args), name);

	/// Calls the intrinsic declared for the overloaded types.
	public CallBase CallIntrinsic(StringView intrinsic, Span<IRType> overloads, Span<Value> args, StringView name = default) =>
		Call(Intrinsic.Get(intrinsic).Declare(Module, params overloads), args, name);

	/// An alignment of 0 is left out.
	public CallBase MemSet(Value pointer, Value value, Value size, uint64 align, bool isVolatile = false)
	{
		let call = CallIntrinsic("llvm.memset", scope IRType[](pointer.mType, size.mType),
			scope Value[](pointer, value, size, mContext.GetBool(isVolatile)));
		if (align != 0)
			call.SetParamAlign(0, align);
		return call;
	}

	/// The size as i64, multiplied by vscale at run time if it is scalable.
	public Value TypeSize(TypeSize size)
	{
		if (!size.IsScalable)
			return GetInt64(size.mSize);
		let vscale = CallIntrinsic("llvm.vscale", scope IRType[](mContext.Int64Type), default);
		return (size.mSize == 1) ? vscale : Binary(.Mul, vscale, size.mSize, default, .NUW);
	}

	/// intrinsic is llvm.memcpy, llvm.memcpy.inline or llvm.memmove.
	public CallBase MemTransfer(StringView intrinsic, Value dest, uint64 destAlign, Value source, uint64 sourceAlign, Value size, bool isVolatile = false)
	{
		let call = CallIntrinsic(intrinsic, scope IRType[](dest.mType, source.mType, size.mType),
			scope Value[](dest, source, size, mContext.GetBool(isVolatile)));
		if (destAlign != 0)
			call.SetParamAlign(0, destAlign);
		if (sourceAlign != 0)
			call.SetParamAlign(1, sourceAlign);
		return call;
	}

	public Instruction Br(BasicBlock target) => Insert(new Instruction(.Br, mContext.VoidType, target));
	public Instruction CondBr(Value condition, BasicBlock ifTrue, BasicBlock ifFalse) =>
		Insert(new Instruction(.Br, mContext.VoidType, condition, ifTrue, ifFalse));
	public Instruction Unreachable() => Insert(new Instruction(.Unreachable, mContext.VoidType));
}
