// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/Constants.h and llvm/lib/IR/Constants.cpp
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.ADT;

namespace BeefLLVM.IR;

/// A value fixed at link time. Constants other than globals are uniqued by their Context.
abstract class Constant : User
{
	/// Unique within the context; uniquing keys are built from it.
	public int mConstantId;
	/// Where the context finds this constant again. Empty for globals.
	public UniqueKey mKey;

	public this(IRType type) : base(type)
	{
		mConstantId = type.mContext.NextConstantId();
	}

	public override bool TracksUses => true;

	/// The all-zero-bits value of the type.
	public virtual bool IsNullValue => false;

	/// Rebuilds this constant with an operand exchanged and moves its users over.
	public virtual void HandleOperandChange(Value from, Value to)
	{
		let operands = scope List<Constant>();
		for (int i < NumOperands)
		{
			let operand = GetOperand(i);
			operands.Add((Constant)((operand == from) ? to : operand));
		}
		let replacement = WithOperands(operands);
		// The old constant stays allocated until the context goes, but nothing can reach it any more.
		Context.ForgetConstant(this);
		DropAllReferences();
		if (replacement != this)
			ReplaceAllUsesWith(replacement);
	}

	/// The same kind of constant over other operands.
	public virtual Constant WithOperands(Span<Constant> operands)
	{
		Runtime.FatalError("constant has no operands to replace");
	}

	/// Element of an aggregate or vector constant, or null when it is not known.
	public virtual Constant GetElement(int index) => null;

	/// The value every element shares, or null.
	public Constant SplatValue
	{
		get
		{
			if (let splat = this as ConstantSplat)
				return splat.Element;
			if (mType.IsScalableVector && IsNullValue)
				return Context.GetNull(mType.ElementType);
			if (this is PoisonValue)
				return Context.GetPoison(mType.ElementType);
			let shuffle = this as ConstantExpr;
			if ((shuffle != null) && (shuffle.mOpcode == .ShuffleVector) && (shuffle.GetOperand(1) is UndefValue))
			{
				// Splats of numbers are written like this too: the first lane inserted into nothing.
				let insert = shuffle.GetOperand(0) as ConstantExpr;
				if ((insert != null) && (insert.mOpcode == .InsertElement) && (insert.GetOperand(0) is UndefValue))
				{
					let index = insert.GetOperand(2) as ConstantInt;
					bool isSplat = (index != null) && index.IsNullValue;
					for (let lane in shuffle.mMask)
						isSplat &= lane == 0;
					if (isSplat)
						return (Constant)insert.GetOperand(1);
				}
			}
			if (mType.mKind != .FixedVector)
				return null;
			let first = GetElement(0);
			for (int i = 1; i < (int)mType.NumElements; i++)
			{
				if (GetElement(i) != first)
					return null;
			}
			return first;
		}
	}
}

/// Constants without operands.
abstract class ConstantData : Constant
{
	public this(IRType type) : base(type)
	{
	}

	public override bool TracksUses => false;
}

class ConstantInt : ConstantData
{
	public readonly APInt mValue;

	public this(IRType type, APInt value) : base(type)
	{
		mValue = value;
	}

	public override bool IsNullValue => mValue.IsZero;
	public uint64 ZExtValue => mValue.ZExtValue;
	public int64 SExtValue => mValue.SExtValue;
}

class ConstantFP : ConstantData
{
	public readonly APFloat mValue;

	public this(IRType type, APFloat value) : base(type)
	{
		mValue = value;
	}

	public override bool IsNullValue => mValue.mBits.IsZero;
}

class ConstantPointerNull : ConstantData
{
	public this(IRType type) : base(type)
	{
	}

	public override bool IsNullValue => true;
}

/// Zero of an array, struct, vector or target type.
class ConstantAggregateZero : ConstantData
{
	public this(IRType type) : base(type)
	{
	}

	public override bool IsNullValue => true;

	public override Constant GetElement(int index)
	{
		let type = mType.GetTypeAtIndex((uint64)index);
		return (type != null) ? Context.GetNull(type) : null;
	}
}

class ConstantTokenNone : ConstantData
{
	public this(IRType type) : base(type)
	{
	}

	public override bool IsNullValue => true;
}

class UndefValue : ConstantData
{
	public this(IRType type) : base(type)
	{
	}

	public override Constant GetElement(int index)
	{
		let type = mType.GetTypeAtIndex((uint64)index);
		return (type == null) ? null : (this is PoisonValue) ? Context.GetPoison(type) : Context.GetUndef(type);
	}
}

class PoisonValue : UndefValue
{
	public this(IRType type) : base(type)
	{
	}
}

/// An array of i8 whose elements are all plain integers.
class ConstantString : ConstantData
{
	public readonly String mBytes ~ delete _;

	public this(IRType type, StringView bytes) : base(type)
	{
		mBytes = new .(bytes);
	}

	public override Constant GetElement(int index) => (index < mBytes.Length) ? Context.GetInt(mType.ElementType, (uint8)mBytes[index]) : null;
}

/// Array, struct or fixed vector with explicit elements.
class ConstantAggregate : Constant
{
	/// Simple numbers, which upstream stores without operands. (ConstantDataSequential)
	readonly bool mIsData;

	public this(IRType type, Span<Constant> elements) : base(type)
	{
		ReserveOperands(elements.Length);
		var isData = !type.IsStruct && IsDataElement(type.ElementType);
		for (let element in elements)
		{
			AddOperand(element);
			isData &= (element is ConstantInt) || (element is ConstantFP);
		}
		mIsData = isData;
	}

	public static bool IsDataElement(IRType type)
	{
		switch (type.mKind)
		{
		case .Half, .BFloat, .Float, .Double: return true;
		case .Integer: return (type.BitWidth == 8) || (type.BitWidth == 16) || (type.BitWidth == 32) || (type.BitWidth == 64);
		default: return false;
		}
	}

	public override bool TracksUses => !mIsData;
	public override Constant GetElement(int index) => (index < NumOperands) ? (Constant)GetOperand(index) : null;
	public override Constant WithOperands(Span<Constant> operands) => Context.GetAggregate(mType, operands);
}

/// A scalable vector whose elements are all the same.
class ConstantSplat : Constant
{
	public this(IRType type, Constant element) : base(type)
	{
		AddOperand(element);
	}

	public Constant Element => (Constant)GetOperand(0);
	public override Constant WithOperands(Span<Constant> operands) => Context.GetSplat(mType, operands[0]);
}

class ConstantExpr : Constant
{
	public readonly Opcode mOpcode;
	public InstFlags mFlags;
	/// getelementptr only.
	public IRType mSourceType;
	public bool mHasInRange;
	public APInt mInRangeLow;
	public APInt mInRangeHigh;
	/// shufflevector only.
	public List<int32> mMask ~ delete _;

	public this(Opcode opcode, IRType type, Span<Constant> operands) : base(type)
	{
		mOpcode = opcode;
		for (let operand in operands)
			AddOperand(operand);
	}

	public override Constant WithOperands(Span<Constant> operands)
	{
		if (mOpcode == .GetElementPtr)
			return ConstantFold.GetGEP(mSourceType, operands, mFlags, mHasInRange, mInRangeLow, mInRangeHigh);
		switch (mOpcode)
		{
		case .ExtractElement: return ConstantFold.GetExtractElement(operands[0], operands[1]);
		case .InsertElement: return ConstantFold.GetInsertElement(operands[0], operands[1], operands[2]);
		case .ShuffleVector: return ConstantFold.GetShuffleVector(operands[0], operands[1], mMask);
		default:
			if (mOpcode.IsCast)
				return ConstantFold.GetCast(mOpcode, operands[0], mType);
			if (operands.Length == 2)
				return ConstantFold.GetBinary(mOpcode, operands[0], operands[1], mFlags);
		}
		return Context.GetExpr(mOpcode, mType, operands, mFlags, (mMask != null) ? mMask : default(Span<int32>));
	}
}

class BlockAddress : Constant
{
	public this(IRType type, BasicBlock block) : base(type)
	{
		AddOperand(block);
	}

	public IRFunction Func => Block.mFunc;
	public BasicBlock Block => (BasicBlock)mOperands[0].mValue;

	/// There is one address for each block.
	public override void HandleOperandChange(Value from, Value to)
	{
		let block = to as BasicBlock;
		if (block != null)
		{
			for (let use in block.Uses)
			{
				if (!(use.mUser is BlockAddress))
					continue;
				let existing = (BlockAddress)use.mUser;
				DropAllReferences();
				ReplaceAllUsesWith(existing);
				return;
			}
		}
		SetOperand(0, to);
	}
}

enum GlobalWrapperKind
{
	DSOLocalEquivalent,
	NoCFI
}

/// dso_local_equivalent @f and no_cfi @f.
class GlobalWrapper : Constant
{
	public readonly GlobalWrapperKind mKind;

	public this(GlobalWrapperKind kind, GlobalValue global) : base(global.mType)
	{
		mKind = kind;
		AddOperand(global);
	}

	public override Constant WithOperands(Span<Constant> operands) => Context.GetGlobalWrapper(mKind, (GlobalValue)operands[0]);
}

/// ptrauth (ptr pointer, i32 key, i64 discriminator, ptr address discriminator, ptr deactivation symbol).
class ConstantPtrAuth : Constant
{
	public this(IRType type, Span<Constant> operands) : base(type)
	{
		for (let operand in operands)
			AddOperand(operand);
	}

	public override Constant WithOperands(Span<Constant> operands) => Context.GetPtrAuth(operands);
}
