// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/{Type,DerivedTypes}.h and llvm/lib/IR/Type.cpp
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.ADT;

namespace BeefLLVM.IR;

enum TypeKind
{
	Half,
	BFloat,
	Float,
	Double,
	X86FP80,
	FP128,
	PPCFP128,
	Void,
	Label,
	Metadata,
	X86AMX,
	Token,
	Integer,
	Pointer,
	Function,
	Struct,
	Array,
	FixedVector,
	ScalableVector,
	TargetExt
}

/// An IR type. Types are uniqued by their Context, so equal types are the same object; the exception is
/// named structs, which are distinct even when their bodies match.
/// (Upstream calls this Type, which would clash with System.Type.)
class IRType
{
	public readonly Context mContext;
	public readonly TypeKind mKind;
	/// Unique within the context.
	public readonly int mId;
	/// Integer width, pointer address space, or element count of arrays and vectors.
	public uint64 mNumber;
	/// Struct fields, type parameters, the element type, or a function's return type and parameters.
	public List<IRType> mContained = new .() ~ delete _;
	/// Name of an identified struct or target type. Null when absent.
	public String mName ~ delete _;
	public List<uint32> mIntParams ~ delete _;
	public bool mPacked;
	public bool mVarArg;
	/// An identified struct whose body has not been set.
	public bool mOpaque;
	/// A struct written out in place rather than identified.
	public bool mLiteral;

	public this(Context context, TypeKind kind, int id)
	{
		mContext = context;
		mKind = kind;
		mId = id;
	}

	public bool IsVoid => mKind == .Void;
	public bool IsInteger => mKind == .Integer;
	public bool IsPointer => mKind == .Pointer;
	public bool IsFunction => mKind == .Function;
	public bool IsStruct => mKind == .Struct;
	public bool IsArray => mKind == .Array;
	public bool IsVector => (mKind == .FixedVector) || (mKind == .ScalableVector);
	public bool IsScalableVector => mKind == .ScalableVector;
	public bool IsAggregate => IsStruct || IsArray;
	public bool IsFloatingPoint => mKind <= .PPCFP128;
	public bool IsLabel => mKind == .Label;
	public bool IsToken => mKind == .Token;
	/// Tokens and the target types that behave like them, which phi nodes cannot merge.
	public bool IsTokenLike => IsToken || (IsTargetExt && mName.StartsWith("dx.") && (mName != "dx.Padding"));
	public bool IsMetadata => mKind == .Metadata;
	public bool IsTargetExt => mKind == .TargetExt;
	public bool IsIntegerOf(int width) => IsInteger && (mNumber == (uint64)width);
	/// Usable as the type of an instruction result.
	public bool IsFirstClass => (mKind != .Void) && (mKind != .Function) && !mOpaque;
	public bool IsSingleValue => IsFloatingPoint || IsInteger || IsPointer || IsVector || (mKind == .X86AMX) || IsTargetExt;
	public bool IsIntOrIntVector => ScalarType.IsInteger;
	public bool IsFPOrFPVector => ScalarType.IsFloatingPoint;
	public bool IsPtrOrPtrVector => ScalarType.IsPointer;

	/// Integer width.
	public int BitWidth
	{
		get
		{
			Debug.Assert(IsInteger);
			return (int)mNumber;
		}
	}

	public int AddressSpace => (int)ScalarType.mNumber;
	public uint64 NumElements => mNumber;
	public IRType ElementType => mContained[0];
	/// The element type of a vector, otherwise the type itself.
	public IRType ScalarType => IsVector ? mContained[0] : this;

	public IRType ReturnType => mContained[0];
	public int NumParams => mContained.Count - 1;
	public IRType GetParam(int index) => mContained[index + 1];

	public FloatKind FloatKind
	{
		get
		{
			switch (mKind)
			{
			case .Half: return .Half;
			case .BFloat: return .BFloat;
			case .Float: return .Single;
			case .Double: return .Double;
			case .X86FP80: return .X87Extended;
			case .FP128: return .Quad;
			case .PPCFP128: return .PPCDoubleDouble;
			default: Runtime.FatalError("not a floating-point type");
			}
		}
	}

	/// Size of a scalar or vector without padding; 0 for types whose size depends on the data layout.
	public int PrimitiveSizeInBits
	{
		get
		{
			if (IsInteger)
				return (int)mNumber;
			if (IsFloatingPoint)
				return FloatKind.SizeInBits;
			if (IsVector)
				return (int)mNumber * ElementType.PrimitiveSizeInBits;
			if (mKind == .X86AMX)
				return 8192;
			return 0;
		}
	}

	/// The same shape with another scalar type: a vector for vectors, otherwise the scalar.
	public IRType WithScalarType(IRType scalar) => IsVector ? mContext.GetVector(scalar, mNumber, IsScalableVector) : scalar;

	/// Target types only: the type they are laid out like in memory, or void for those that never are in memory.
	public IRType LayoutType
	{
		get
		{
			if ((mName == "spirv.Image") || (mName == "spirv.SignedImage"))
				return mContext.GetPointer();
			if (mName == "spirv.Type")
			{
				let size = mIntParams[1], align = mIntParams[2];
				return ((size > 0) && (align > 0)) ? mContext.GetArray(mContext.GetInt((int)align), size * 8 / align) : mContext.Int32Type;
			}
			if ((mName == "spirv.IntegralConstant") || (mName == "spirv.Literal"))
				return mContext.VoidType;
			if ((mName == "spirv.Padding") || (mName == "dx.Padding"))
				return mContext.GetArray(mContext.Int8Type, mIntParams[0]);
			if (mName.StartsWith("spirv.") || mName.StartsWith("dx."))
				return mContext.GetPointer();
			if (mName == "aarch64.svcount")
				return mContext.GetVector(mContext.Int1Type, 16, true);
			if (mName == "riscv.vector.tuple")
				return mContext.GetVector(mContext.Int8Type, Math.Max(mContained[0].NumElements, 8) * mIntParams[0], true);
			if (mName == "amdgcn.named.barrier")
				return mContext.GetVector(mContext.Int32Type, 4);
			if (mName == "llvm.test.vectorelement")
				return mContext.Int32Type;
			return mContext.VoidType;
		}
	}

	/// The size is a multiple of vscale.
	public bool IsScalable
	{
		get
		{
			switch (mKind)
			{
			case .ScalableVector: return true;
			case .Array: return ElementType.IsScalable;
			case .TargetExt: return LayoutType.IsScalableVector;
			case .Struct:
				for (let field in mContained)
				{
					if (field.IsScalable)
						return true;
				}
				return false;
			default: return false;
			}
		}
	}

	public bool CanBeVectorElement => IsTargetExt && (mName == "llvm.test.vectorelement");

	/// Has a size in memory.
	public bool IsSized
	{
		get
		{
			switch (mKind)
			{
			case .Void, .Label, .Metadata, .Token, .Function: return false;
			case .Array: return ElementType.IsSized;
			case .Struct:
				if (mOpaque)
					return false;
				// Scalable vectors make a struct unsized, unless all fields are the same.
				if (!mContained.IsEmpty && mContained[0].IsScalableVector)
				{
					bool allSame = true;
					for (let field in mContained)
						allSame &= field == mContained[0];
					return allSame;
				}
				for (let field in mContained)
				{
					if (field.IsScalable || !field.IsSized)
						return false;
				}
				return true;
			case .TargetExt: return LayoutType.IsSized;
			default: return true;
			}
		}
	}

	/// Type of element index inside an aggregate, or null when out of range.
	public IRType GetTypeAtIndex(uint64 index)
	{
		if (IsStruct)
			return (index < (uint64)mContained.Count) ? mContained[(int)index] : null;
		if (IsArray || IsVector)
			return ElementType;
		return null;
	}

	public void SetBody(Span<IRType> fields, bool isPacked)
	{
		Debug.Assert(IsStruct && !mLiteral);
		mContained.Clear();
		mContained.AddRange(fields);
		mPacked = isPacked;
		mOpaque = false;
	}

	/// Appends the type as written in IR. Identified structs print as their name.
	public override void ToString(String strBuffer) => scope TypePrinter().Print(this, strBuffer);
}
