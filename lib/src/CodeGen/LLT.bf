// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGenTypes/LowLevelType.h and llvm/lib/CodeGenTypes/LowLevelType.cpp
using System;

namespace BeefLLVM.CodeGen;

/// What the machine code level knows of a type: whether it is a pointer, how many bits it has, and how many elements.
struct LLT : IHashable, IEquatable<LLT>
{
	enum Flags : uint8
	{
		case None = 0, Scalar = 1, Pointer = 2, Vector = 4, Scalable = 8;
	}

	Flags mFlags;
	uint16 mCount;
	uint32 mAddressSpace;
	uint32 mScalarBits;

	this(Flags flags, int scalarBits, int addressSpace, int count)
	{
		mFlags = flags;
		mScalarBits = (.)scalarBits;
		mAddressSpace = (.)addressSpace;
		mCount = (.)count;
	}

	public static Self None => default;
	public static Self Token => .(.Scalar, 0, 0, 0);
	public static Self Scalar(int bits) => .(.Scalar, bits, 0, 0);
	public static Self Pointer(int addressSpace, int bits) => .(.Pointer, bits, addressSpace, 0);
	public static Self Vector(int count, Self element, bool isScalable = false) =>
		.((element.mFlags & .Pointer) | .Vector | (isScalable ? .Scalable : Flags.None), (.)element.mScalarBits, (.)element.mAddressSpace, count);
	public static Self Vector(int count, int scalarBits, bool isScalable = false) => Vector(count, Scalar(scalarBits), isScalable);

	public static Self Of(MVT type)
	{
		if (type.IsVector)
			return ((type.Count == 1) && !type.IsScalableVector) ? Scalar(type.ScalarBits) : Vector(type.Count, type.ScalarBits, type.IsScalableVector);
		return (type == .Invalid) ? None : Scalar(type.Bits);
	}

	/// The type of a value in memory.
	public static Self Of(EVT type)
	{
		if (type.IsSimple)
			return Of(type.Simple);
		return type.IsVector ? Vector(type.Count, type.ScalarBits, type.IsScalableVector) : Scalar(type.Bits);
	}

	public bool IsValid => mFlags != .None;
	public bool IsScalar => mFlags == .Scalar;
	public bool IsToken => IsScalar && (mScalarBits == 0);
	public bool IsVector => (mFlags & .Vector) != 0;
	public bool IsPointer => mFlags == .Pointer;
	public bool IsPointerOrPointerVector => (mFlags & .Pointer) != 0;
	public bool IsScalableVector => (mFlags & .Scalable) != 0;
	public int Count => mCount;
	public int ScalarBits => mScalarBits;
	public int AddressSpace => mAddressSpace;
	/// The smallest size if it is scalable.
	public int Bits => IsVector ? (ScalarBits * mCount) : ScalarBits;
	public int Bytes => (Bits + 7) / 8;
	public Self Element => IsPointerOrPointerVector ? Pointer(mAddressSpace, mScalarBits) : Scalar(mScalarBits);
	public Self ScalarType => IsVector ? Element : this;

	public static bool operator==(Self a, Self b) => (a.mFlags == b.mFlags) && (a.mCount == b.mCount) && (a.mAddressSpace == b.mAddressSpace) &&
		(a.mScalarBits == b.mScalarBits);
	public static bool operator!=(Self a, Self b) => !(a == b);
	public bool Equals(Self other) => this == other;
	public int GetHashCode() => (int)mFlags | (mCount << 4) | (((int)mAddressSpace ^ ((int)mScalarBits << 8)) << 20);

	public override void ToString(String strBuffer)
	{
		if (IsVector)
		{
			strBuffer.AppendF($"<{IsScalableVector ? "vscale x " : ""}{mCount} x ");
			Element.ToString(strBuffer);
			strBuffer.Append('>');
		}
		else if (IsPointer)
			strBuffer.AppendF($"p{mAddressSpace}");
		else if (IsValid)
			strBuffer.AppendF($"s{mScalarBits}");
		else
			strBuffer.Append("LLT_invalid");
	}
}
