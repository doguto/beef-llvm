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
		if (name.Ptr != null)
			mBlock.mFunc.mSymbols.SetName(inst, scope $"{mPrefix}{name}");
		if (mLocation != null)
			inst.DebugLoc = mLocation;
		return inst;
	}

	// Constants

	public Constant GetInt(IRType type, uint64 value) => mContext.GetInt(type, value);
	public Constant GetInt32(uint64 value) => mContext.GetInt(mContext.Int32Type, value);
	public Constant GetInt64(uint64 value) => mContext.GetInt(mContext.Int64Type, value);

	// Arithmetic

	public Value Binary(Opcode opcode, Value a, Value b, StringView name = default, InstFlags flags = .None)
	{
		if ((a is Constant) && (b is Constant))
		{
			let folded = ((opcode == .Add) || (opcode == .Sub) || (opcode == .Xor)) ? ConstantFold.GetBinary(opcode, (.)a, (.)b, flags) :
				ConstantFold.FoldBinary(opcode, (.)a, (.)b);
			if (folded != null)
				return folded;
		}
		return Insert(new Instruction(opcode, a.mType, a, b) { mFlags = flags }, name);
	}

	/// With a number as the second operand.
	public Value Binary(Opcode opcode, Value a, uint64 b, StringView name = default, InstFlags flags = .None) =>
		Binary(opcode, a, mContext.GetInt(a.mType, b), name, flags);

	public Value Compare(CmpPredicate predicate, Value a, Value b, StringView name = default)
	{
		if ((a is Constant) && (b is Constant))
		{
			let folded = ConstantFold.FoldCompare(predicate, (.)a, (.)b);
			if (folded != null)
				return folded;
		}
		return Insert(new CmpInst(predicate, a.mType.WithScalarType(mContext.Int1Type), a, b), name);
	}

	public Value Cast(Opcode opcode, Value value, IRType type, StringView name = default, InstFlags flags = .None)
	{
		if (value.mType == type)
			return value;
		if (let constant = value as Constant)
		{
			Constant folded;
			switch (opcode)
			{
			case .Trunc, .PtrToInt, .PtrToAddr, .IntToPtr, .BitCast, .AddrSpaceCast: folded = ConstantFold.GetCast(opcode, constant, type);
			default: folded = ConstantFold.FoldCast(opcode, constant, type);
			}
			if (folded != null)
				return folded;
		}
		return Insert(new Instruction(opcode, type, value) { mFlags = flags }, name);
	}

	public Value PointerCast(Value value, IRType type, StringView name = default) =>
		Cast((value.mType.AddressSpace == type.AddressSpace) ? .BitCast : .AddrSpaceCast, value, type, name);

	/// Branch weights and !unpredictable are taken from metadataFrom.
	public Value Select(Value condition, Value ifTrue, Value ifFalse, StringView name = default, Instruction metadataFrom = null)
	{
		if ((condition is Constant) && (ifTrue is Constant) && (ifFalse is Constant))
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

	public Value GEP(IRType sourceType, Value pointer, Span<Value> indices, StringView name = default, InstFlags flags = .None)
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
		if ((constants.Count == operands.Count) && !sourceType.IsScalable)
			return ConstantFold.GetGEP(sourceType, constants, flags);
		let inst = new GetElementPtrInst(mContext.GetGEPType(pointer, operands), sourceType, params operands);
		inst.mFlags = flags;
		return Insert(inst, name);
	}

	public Value PtrAdd(Value pointer, Value offset, StringView name = default, InstFlags flags = .None) =>
		GEP(mContext.Int8Type, pointer, scope Value[](offset), name, flags);

	// Vectors and aggregates

	public Value ExtractElement(Value vector, Value index, StringView name = default)
	{
		if ((vector is Constant) && (index is Constant))
			return ConstantFold.GetExtractElement((.)vector, (.)index);
		return Insert(new Instruction(.ExtractElement, vector.mType.ElementType, vector, index), name);
	}

	public Value InsertElement(Value vector, Value element, Value index, StringView name = default)
	{
		if ((vector is Constant) && (element is Constant) && (index is Constant))
			return ConstantFold.GetInsertElement((.)vector, (.)element, (.)index);
		return Insert(new Instruction(.InsertElement, vector.mType, vector, element, index), name);
	}

	/// Null for b means poison.
	public Value Shuffle(Value a, Value b, Span<int32> mask, StringView name = default)
	{
		let second = b ?? mContext.GetPoison(a.mType);
		if ((a is Constant) && (second is Constant))
			return ConstantFold.GetShuffleVector((.)a, (.)second, mask);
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
		if (let constant = aggregate as Constant)
		{
			let folded = ConstantFold.FoldExtractValue(constant, indices);
			if (folded != null)
				return folded;
		}
		return Insert(new ValueIndexInst(.ExtractValue, ValueIndexInst.GetIndexedType(aggregate.mType, indices), indices, aggregate), name);
	}

	public Value InsertValue(Value aggregate, Value element, Span<uint32> indices, StringView name = default)
	{
		if ((aggregate is Constant) && (element is Constant))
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
