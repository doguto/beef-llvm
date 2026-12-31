// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of queries of llvm/lib/IR/Constants.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace BeefLLVM.IR;

extension Constant
{
	/// The smallest range that holds every lane.
	public ConstantRange ToConstantRange()
	{
		if (let integer = this as ConstantInt)
			return ConstantRange(integer.mValue);
		int width = mType.ScalarSizeInBits;
		if (!mType.IsVector)
			return ConstantRange.GetFull(width);
		if (let splat = GetSplatValue(true) as ConstantInt)
			return ConstantRange(splat.mValue);
		if (mType.IsScalableVector || (this is UndefValue) || (this is PoisonValue))
			return ConstantRange.GetFull(width);
		var result = ConstantRange.GetEmpty(width);
		for (int i < (int)mType.NumElements)
		{
			let lane = GetAggregateElement(i);
			if (lane is PoisonValue)
				continue;
			let integer = lane as ConstantInt;
			if (integer == null)
				return ConstantRange.GetFull(width);
			result = result.UnionWith(ConstantRange(integer.mValue));
		}
		return result;
	}
}

extension Constant
{
	/// Operands of constants are constants, except for the block of a blockaddress.
	public new Constant GetOperand(int index) => (Constant)mOperands[index].mValue;

	/// False for values that are only known after linking or loading.
	public bool IsManifestConstant
	{
		get
		{
			if ((this is ConstantPtrAuth) || (this is UndefValue))
				return false;
			if ((this is ConstantAggregate) || (this is ConstantExpr))
			{
				for (int i < NumOperands)
				{
					if (!GetOperand(i).IsManifestConstant)
						return false;
				}
				return true;
			}
			return (this is ConstantData) || (this is UndefValue);
		}
	}
}

extension ConstantAggregate
{
	/// A vector of the elements.
	public static Constant Get(Span<Constant> elements)
	{
		let type = elements[0].mType;
		return type.mContext.GetAggregate(type.mContext.GetVector(type, (uint64)elements.Length), elements);
	}
	public static Constant Get(IRType type, params Span<Constant> elements) => type.mContext.GetAggregate(type, elements);
	public static Constant Splat(ElementCount count, Constant element) => element.Context.GetSplat(IRType.Vector(element.mType, count), element);
}

extension ConstantExpr
{
	/// The offsets that may be accessed through a getelementptr, or null.
	public ConstantRange? InRange => mHasInRange ? ConstantRange(mInRangeLow, mInRangeHigh) : null;

	public static Constant GetElementPtr(IRType sourceType, Constant pointer, Span<Constant> indices, InstFlags flags = .None, ConstantRange? inRange = null)
	{
		let operands = scope List<Constant>()..Add(pointer)..AddRange(indices);
		if (inRange.HasValue)
			return ConstantFold.GetGEP(sourceType, operands, flags, true, inRange.Value.Lower, inRange.Value.Upper);
		return ConstantFold.GetGEP(sourceType, operands, flags);
	}
	public static Constant GetElementPtr(IRType sourceType, Constant pointer, Constant index, InstFlags flags = .None, ConstantRange? inRange = null) =>
		GetElementPtr(sourceType, pointer, scope Constant[](index), flags, inRange);
}

extension User
{
	public Use* GetOperandUse(int index) => mOperands + index;

	/// For getelementptr instructions and expressions.
	public ConstantRange? GEPInRange => (this as ConstantExpr)?.InRange;
}

extension DataLayout
{
	public IRType GetAddressType(IRType pointer) => pointer.WithScalarType(pointer.mContext.GetInt(IndexBits(pointer.ScalarType.AddressSpace)));
	/// The bits of the pointers may change on their own.
	public bool MustNotIntroducePtrToInt(IRType type) => type.ScalarType.IsPointer && GetPointerSpec(type.ScalarType.AddressSpace).mUnstable;
	/// An integer does not hold all of the pointers.
	public bool MustNotIntroduceIntToPtr(IRType type) => type.ScalarType.IsPointer &&
		(GetPointerSpec(type.ScalarType.AddressSpace).mUnstable || GetPointerSpec(type.ScalarType.AddressSpace).mExternalState);

	static APInt GetElementIndex(TypeSize elementSize, ref APInt offset)
	{
		int width = offset.Width;
		let size = (uint64)elementSize;
		// Zero or scalable elements are skipped, as are those that are too large for the arithmetic below.
		if (elementSize.IsScalable || (size == 0) || ((width <= 64) && ((size >> (width - 1)) != 0)))
			return APInt.Zero(width);
		let divisor = APInt(width, size);
		var index = offset.SDiv(divisor);
		offset -= index * divisor;
		if (offset.IsNegative)
		{
			// A positive rest allows struct indexing.
			index -= APInt.One(width);
			offset += divisor;
		}
		return index;
	}

	/// Moves type to the element that the offset lies in and leaves the offset within it. Null when there is none.
	public APInt? GetGEPIndexForOffset(ref IRType type, ref APInt offset)
	{
		if (type.IsArray)
		{
			type = type.ElementType;
			return GetElementIndex(TypeAllocSize(type), ref offset);
		}
		if (type.IsStruct)
		{
			let layout = GetStructLayout(type);
			let position = offset.LimitedValue();
			if (position >= layout.mSize)
				return null;
			int index = layout.FieldContaining(position);
			offset -= APInt(offset.Width, layout.mOffsets[index]);
			type = type.mContained[index];
			return APInt(32, (uint64)index);
		}
		return null;
	}

	/// The indices that reach the offset as far as possible.
	public void GetGEPIndicesForOffset(ref IRType type, ref APInt offset, List<APInt> indices)
	{
		indices.Add(GetElementIndex(TypeAllocSize(type), ref offset));
		while (!offset.IsZero)
		{
			let index = GetGEPIndexForOffset(ref type, ref offset);
			if (index == null)
				break;
			indices.Add(index.Value);
		}
	}
}

extension Instruction
{
	/// The cast from one type to another, see CastInst::getCastOpcode.
	public static Opcode GetCastOpcode(Value value, bool isSourceSigned, IRType toType, bool isResultSigned)
	{
		var from = value.mType;
		var to = toType;
		if (from == to)
			return .BitCast;
		if (from.IsVector && to.IsVector && (from.ElementCount == to.ElementCount))
		{
			from = from.ElementType;
			to = to.ElementType;
		}
		let fromBits = from.PrimitiveSizeInBits;
		let toBits = to.PrimitiveSizeInBits;
		if (to.IsInteger)
		{
			if (from.IsInteger)
				return (toBits < fromBits) ? .Trunc : (toBits == fromBits) ? .BitCast : isSourceSigned ? .SExt : .ZExt;
			if (from.IsFloatingPoint)
				return isResultSigned ? .FPToSI : .FPToUI;
			return from.IsPointer ? .PtrToInt : .BitCast;
		}
		if (to.IsFloatingPoint)
		{
			if (from.IsInteger)
				return isSourceSigned ? .SIToFP : .UIToFP;
			if (from.IsFloatingPoint)
				return (toBits < fromBits) ? .FPTrunc : (toBits > fromBits) ? .FPExt : .BitCast;
			return .BitCast;
		}
		if (to.IsPointer)
		{
			if (from.IsPointer)
				return (from.AddressSpace != to.AddressSpace) ? .AddrSpaceCast : .BitCast;
			return .IntToPtr;
		}
		return .BitCast;
	}
}

extension Opcode
{
	public bool IsUnaryOp => this == .FNeg;
}

extension GlobalValue
{
	public DataLayout DataLayout => mModule.mDataLayout;
	public bool HasHiddenVisibility => mVisibility == .Hidden;
	public bool HasProtectedVisibility => mVisibility == .Protected;
}

extension ConstantFP
{
	public static Constant NegativeZero(IRType type) => Zero(type, true);
}

extension ConstantInt
{
	public bool Uge(uint64 value) => mValue.UGe(value);
}

extension ConstantPointerNull
{
	public static Constant Get(IRType type) => type.mContext.GetNull(type);
}

extension CmpInst
{
	/// Equal operands can replace each other when this is true, or false with invert.
	public bool IsEquivalence(bool invert = false)
	{
		switch (invert ? mPredicate.Inverse : mPredicate)
		{
		case .IEQ:
			return true;
		case .UEQ:
			if (!HasNoNaNs)
				return false;
			fallthrough;
		case .OEQ:
			// Zeros of different signs are equal, and so are flushed denormals.
			let constant = (GetOperand(0) as Constant) ?? (GetOperand(1) as Constant);
			return (constant != null) && PatternMatch.Match(constant, PatternMatch.m_NonZeroNotDenormalFP());
		default:
			return false;
		}
	}
}

/// Of llvm.experimental.gc.relocate.
extension CallBase
{
	/// The statepoint, or undef.
	public Value Statepoint
	{
		get
		{
			let token = GetOperand(0);
			if (token is UndefValue)
				return token;
			if (token is Constant)
				return Context.GetUndef(token.mType);
			if (!(token is LandingPadInst))
				return token;
			// The relocation is on the exceptional path of an invoked statepoint.
			return ((Instruction)token).mParent.UniquePredecessor.Terminator;
		}
	}

	Value GCPointer(int operand)
	{
		let statepoint = Statepoint;
		if (statepoint is UndefValue)
			return Context.GetUndef(statepoint.mType);
		let call = (CallBase)statepoint;
		let index = (int)((ConstantInt)GetOperand(operand)).ZExtValue;
		if (call.mBundles != null)
		{
			for (let bundle in call.mBundles)
			{
				if (bundle.mTag == "gc-live")
					return call.GetOperand(bundle.mBegin + index);
			}
		}
		return call.GetOperand(index);
	}

	public Value BasePtr => GCPointer(1);
	public Value DerivedPtr => GCPointer(2);

	public int NumTotalBundleOperands
	{
		get
		{
			int count = 0;
			if (mBundles != null)
			{
				for (let bundle in mBundles)
					count += bundle.mCount;
			}
			return count;
		}
	}
}
