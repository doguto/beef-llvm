// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/ValueTypes.h, llvm/include/llvm/CodeGenTypes/MachineValueType.h and llvm/lib/CodeGen/ValueTypes.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// Finds vector types by scalability, element and count.
static class VectorTypes
{
	/// Counts from here on are powers of 2 and go by their logarithm.
	const int cSmallCount = 64;
	const int cCountSlots = cSmallCount + 24;
	const int cElements = 32;
	static MVT[2 * cElements * cCountSlots] sVectors;

	static this()
	{
		for (int type = (int)MVT.cFirstVector; type <= (int)MVT.cLastVector; type++)
		{
			let info = MVT.sInfo[type];
			sVectors[SlotOf(info.mElement, info.mCount, (info.mFlags & MVTInfo.cScalable) != 0)] = (.)type;
		}
	}

	static int SlotOf(MVT element, int count, bool isScalable)
	{
		int slot = count;
		if (count >= cSmallCount)
		{
			slot = cSmallCount;
			for (int rest = count; rest > 1; rest >>= 1)
				slot++;
		}
		return ((isScalable ? cElements : 0) + (int)element) * cCountSlots + slot;
	}

	/// Invalid if there is no such type.
	public static MVT Find(MVT element, int count, bool isScalable)
	{
		if ((element == .Invalid) || ((int)element > (int)MVT.ppcf128) || (count <= 0) || (count >= (1 << 23)) || ((count >= cSmallCount) && ((count & (count - 1)) != 0)))
			return .Invalid;
		return sVectors[SlotOf(element, count, isScalable)];
	}
}

extension MVT
{
	public MVTInfo Info => sInfo[(int)this];
	bool HasFlag(uint8 flag) => (sInfo[(int)this].mFlags & flag) != 0;

	public bool IsVector => HasFlag(MVTInfo.cVector);
	public bool IsScalableVector => HasFlag(MVTInfo.cScalable);
	public bool IsFixedLengthVector => IsVector && !IsScalableVector;
	public bool IsInteger => HasFlag(MVTInfo.cInteger);
	public bool IsFloatingPoint => HasFlag(MVTInfo.cFloat);
	public bool IsScalarInteger => (Info.mFlags & (MVTInfo.cInteger | MVTInfo.cVector)) == MVTInfo.cInteger;
	public bool IsOverloaded => HasFlag(MVTInfo.cOverloaded);
	public int Bits => sInfo[(int)this].mBits;
	public int Count => sInfo[(int)this].mCount;
	/// The element type of a vector, or the type itself.
	public Self Scalar => IsVector ? sInfo[(int)this].mElement : this;
	public int ScalarBits => Scalar.Bits;

	/// Invalid if there is no such type.
	public static Self Integer(int bits)
	{
		switch (bits)
		{
		case 1: return .i1;
		case 2: return .i2;
		case 4: return .i4;
		case 8: return .i8;
		case 16: return .i16;
		case 32: return .i32;
		case 64: return .i64;
		case 128: return .i128;
		case 256: return .i256;
		case 512: return .i512;
		default: return .Invalid;
		}
	}

	public static Self FloatingPoint(int bits)
	{
		switch (bits)
		{
		case 16: return .f16;
		case 32: return .f32;
		case 64: return .f64;
		case 80: return .f80;
		case 128: return .f128;
		default: Runtime.FatalError("bad bit width of a floating point type");
		}
	}

	/// Invalid if there is no such type.
	public static Self Vector(Self element, int count, bool isScalable = false) => VectorTypes.Find(element, count, isScalable);

	public Self ChangeElementTypeToInteger() => Vector(Integer(ScalarBits), Count, IsScalableVector);
	public Self ChangeTypeToInteger() => IsVector ? ChangeElementTypeToInteger() : Integer(Bits);
	/// The same number of bits in elements of the given type.
	public Self Recast(Self element) => Vector(element, Bits / element.Bits, IsScalableVector);
	public Self HalfCount => Vector(Scalar, Count / 2, IsScalableVector);
	public Self DoubleCount => Vector(Scalar, Count * 2, IsScalableVector);

	public bool Is16BitVector => IsFixedLengthVector && (Bits == 16);
	public bool Is32BitVector => IsFixedLengthVector && (Bits == 32);
	public bool Is64BitVector => IsFixedLengthVector && (Bits == 64);
	public bool Is128BitVector => IsFixedLengthVector && (Bits == 128);
	public bool Is256BitVector => IsFixedLengthVector && (Bits == 256);
	public bool Is512BitVector => IsFixedLengthVector && (Bits == 512);

	/// The type of a value in IR. Fails on what no register of any target holds; Other instead with handleUnknown.
	public static Self Of(IRType type, bool handleUnknown = false)
	{
		switch (type.mKind)
		{
		case .Void: return .isVoid;
		case .Integer: return Integer(type.BitWidth);
		case .Half: return .f16;
		case .BFloat: return .bf16;
		case .Float: return .f32;
		case .Double: return .f64;
		case .X86FP80: return .f80;
		case .FP128: return .f128;
		case .PPCFP128: return .ppcf128;
		case .X86AMX: return .x86amx;
		case .Pointer: return .iPTR;
		case .FixedVector, .ScalableVector: return Vector(Of(type.ElementType), (int)type.NumElements, type.IsScalableVector);
		default:
			if (handleUnknown)
				return .Other;
			Runtime.FatalError(scope $"no value type for {type}");
		}
	}
}

/// Any type a value can have during instruction selection: an MVT, or an "extended" one that legalization still has to split
/// into registers. Equal types have equal bits.
struct EVT : IHashable, IEquatable<EVT>
{
	const uint64 cExtended = 1UL << 63;
	const uint64 cScalable = 1UL << 62;
	const int cCountShift = 40;
	const uint64 cCountMask = (1 << 22) - 1;
	/// Width of an integer (or of the elements of a vector of integers).
	const int cWidthShift = 16;
	const uint64 cWidthMask = (1 << 24) - 1;

	/// An MVT. Extended types keep the element type in its place if it is not an integer.
	uint64 mRaw;

	public this()
	{
		mRaw = 0;
	}

	public this(MVT type)
	{
		mRaw = (uint64)type;
	}

	this(uint64 raw)
	{
		mRaw = raw;
	}

	public static implicit operator Self(MVT type) => .(type);
	public static bool operator==(Self a, Self b) => a.mRaw == b.mRaw;
	public static bool operator!=(Self a, Self b) => a.mRaw != b.mRaw;
	public static bool operator==(Self a, MVT b) => a.mRaw == (uint64)b;
	public static bool operator!=(Self a, MVT b) => a.mRaw != (uint64)b;
	public bool Equals(Self other) => mRaw == other.mRaw;
	public int GetHashCode() => (int)(mRaw ^ (mRaw >> 32));
	public uint64 RawBits => mRaw;

	public bool IsValid => mRaw != 0;
	public bool IsSimple => (mRaw & cExtended) == 0;
	public bool IsExtended => !IsSimple;
	/// Invalid for extended types.
	public MVT SimpleOrInvalid => IsSimple ? (.)mRaw : .Invalid;
	public MVT Simple
	{
		get
		{
			Runtime.Assert(IsSimple, "expected a simple value type");
			return (.)mRaw;
		}
	}
	MVT ExtendedElement => (.)(mRaw & 0xFFFF);

	public static Self Integer(int bits)
	{
		let simple = MVT.Integer(bits);
		return (simple != .Invalid) ? .(simple) : .(cExtended | ((uint64)bits << cWidthShift));
	}

	public static Self FloatingPoint(int bits) => .(MVT.FloatingPoint(bits));

	public static Self Vector(Self element, int count, bool isScalable = false)
	{
		let simple = MVT.Vector(element.SimpleOrInvalid, count, isScalable);
		if (simple != .Invalid)
			return .(simple);
		Runtime.Assert(!element.IsVector && ((uint64)count <= cCountMask), "bad vector type");
		let kind = element.IsInteger ? ((uint64)element.Bits << cWidthShift) : element.mRaw;
		return .(cExtended | (isScalable ? cScalable : 0) | ((uint64)count << cCountShift) | kind);
	}

	/// The type of a value in IR, with pointers as iPTR.
	public static Self Of(IRType type, bool handleUnknown = false)
	{
		if (type.IsInteger)
			return Integer(type.BitWidth);
		if (type.IsVector)
			return Vector(Of(type.ElementType), (int)type.NumElements, type.IsScalableVector);
		return MVT.Of(type, handleUnknown);
	}

	/// The type of a value in IR, with pointers as integers. Other for what is not a number or a vector of a fixed size.
	public static Self Of(IRType type, DataLayout layout)
	{
		let scalar = type.ScalarType;
		if (type.IsScalableVector || (!scalar.IsInteger && !scalar.IsFloatingPoint && !scalar.IsPointer))
			return .Other;
		let element = scalar.IsPointer ? Integer(layout.PointerBits(scalar.AddressSpace)) : Of(scalar);
		return type.IsVector ? Vector(element, (int)type.NumElements) : element;
	}

	public IRType GetType(Context context)
	{
		if (IsVector)
			return context.GetVector(Scalar.GetType(context), (uint64)Count, IsScalableVector);
		if (IsInteger)
			return context.GetInt(Bits);
		switch (Simple)
		{
		case .isVoid: return context.VoidType;
		case .f16: return context.GetSimple(.Half);
		case .bf16: return context.GetSimple(.BFloat);
		case .f32: return context.FloatType;
		case .f64: return context.DoubleType;
		case .f80: return context.X86FP80Type;
		case .f128: return context.FP128Type;
		case .ppcf128: return context.GetSimple(.PPCFP128);
		case .x86mmx: return context.GetVector(context.Int64Type, 1);
		case .x86amx: return context.GetSimple(.X86AMX);
		case .Metadata: return context.MetadataType;
		default: Runtime.FatalError(scope $"no IR type for {this}");
		}
	}

	public bool IsVector => IsSimple ? ((MVT)mRaw).IsVector : (((mRaw >> cCountShift) & cCountMask) != 0);
	public bool IsScalableVector => IsSimple ? ((MVT)mRaw).IsScalableVector : ((mRaw & cScalable) != 0);
	public bool IsFixedLengthVector => IsVector && !IsScalableVector;
	public bool IsInteger => IsSimple ? ((MVT)mRaw).IsInteger : (ExtendedElement == .Invalid);
	public bool IsScalarInteger => IsInteger && !IsVector;
	public bool IsFloatingPoint => IsSimple ? ((MVT)mRaw).IsFloatingPoint : ExtendedElement.IsFloatingPoint;
	public bool IsOverloaded => IsSimple && ((MVT)mRaw).IsOverloaded;
	/// Of a vector; the smallest one if it is scalable.
	public int Count => IsSimple ? ((MVT)mRaw).Count : (int)((mRaw >> cCountShift) & cCountMask);
	/// The element type of a vector, or the type itself.
	public Self Scalar
	{
		get
		{
			if (IsSimple)
				return .(((MVT)mRaw).Scalar);
			if (!IsVector)
				return this;
			return IsInteger ? Integer((int)((mRaw >> cWidthShift) & cWidthMask)) : .(ExtendedElement);
		}
	}
	public int ScalarBits => IsSimple ? ((MVT)mRaw).ScalarBits : (IsInteger ? (int)((mRaw >> cWidthShift) & cWidthMask) : ExtendedElement.Bits);
	/// The smallest size if it is scalable.
	public int Bits => IsSimple ? ((MVT)mRaw).Bits : (ScalarBits * Math.Max(Count, 1));

	/// How many bytes a store of the type overwrites.
	public int StoreSize => (Bits + 7) / 8;
	public int StoreSizeInBits => StoreSize * 8;
	public int ScalarStoreSize => (ScalarBits + 7) / 8;
	public bool IsZeroSized => Bits == 0;
	public bool IsByteSized => (Bits != 0) && (Bits % 8 == 0);
	/// A power of 2 of at least one byte.
	public bool IsRound => !IsScalableVector && (Bits >= 8) && ((Bits & (Bits - 1)) == 0);

	public bool Is16BitVector => IsFixedLengthVector && (Bits == 16);
	public bool Is32BitVector => IsFixedLengthVector && (Bits == 32);
	public bool Is64BitVector => IsFixedLengthVector && (Bits == 64);
	public bool Is128BitVector => IsFixedLengthVector && (Bits == 128);
	public bool Is256BitVector => IsFixedLengthVector && (Bits == 256);
	public bool Is512BitVector => IsFixedLengthVector && (Bits == 512);
	public bool Is1024BitVector => IsFixedLengthVector && (Bits == 1024);

	public bool BitsEQ(Self other) => (IsScalableVector == other.IsScalableVector) && (Bits == other.Bits);
	/// Whether this is at least as large as the other for any vscale.
	public bool KnownBitsGE(Self other) => (Bits >= other.Bits) && (IsScalableVector || !other.IsScalableVector);
	/// How many times the size of the other fits into that of this without a rest; 0 if it does not, or if that depends on vscale.
	public int SizeFactor(Self other) => ((IsScalableVector == other.IsScalableVector) && (Bits % other.Bits == 0)) ? (Bits / other.Bits) : 0;
	public bool BitsGT(Self other) => Bits > other.Bits;
	public bool BitsGE(Self other) => Bits >= other.Bits;
	public bool BitsLT(Self other) => Bits < other.Bits;
	public bool BitsLE(Self other) => Bits <= other.Bits;

	/// A vector with the same number of other elements.
	public Self ChangeVectorElementType(Self element) => Vector(element, Count, IsScalableVector);
	public Self ChangeElementType(Self element) => IsVector ? ChangeVectorElementType(element.Scalar) : element.Scalar;
	public Self ChangeVectorElementTypeToInteger() => ChangeVectorElementType(Integer(ScalarBits));
	public Self ChangeTypeToInteger() => IsVector ? ChangeVectorElementTypeToInteger() : Integer(Bits);
	/// A vector of the same elements.
	public Self ChangeCount(int count) => Vector(Scalar, count, IsScalableVector);
	public Self HalfCount
	{
		get
		{
			Runtime.Assert(Count % 2 == 0, "splitting a vector, but not in half");
			return ChangeCount(Count / 2);
		}
	}
	public Self DoubleCount => ChangeCount(Count * 2);
	public Self WidenIntegerElements => ChangeVectorElementType(Integer(ScalarBits * 2));

	static int RoundUpToPowerOf2(int value)
	{
		int result = 1;
		while (result < value)
			result <<= 1;
		return result;
	}

	/// The next integer of at least 8 bits whose width is a power of 2.
	public Self RoundInteger => Integer(Math.Max(RoundUpToPowerOf2(Bits), 8));
	public Self HalfSizedInteger
	{
		get
		{
			for (int type = (int)MVT.cFirstInteger; type <= (int)MVT.cLastInteger; type++)
			{
				if (((MVT)type).Bits * 2 >= Bits)
					return .((MVT)type);
			}
			return Integer((Bits + 1) / 2);
		}
	}
	public bool IsPow2Vector => (Count & (Count - 1)) == 0;
	public Self Pow2Vector => IsPow2Vector ? this : ChangeCount(RoundUpToPowerOf2(Count));

	public FloatKind FloatKind
	{
		get
		{
			switch (Scalar.Simple)
			{
			case .f16: return .Half;
			case .bf16: return .BFloat;
			case .f32: return .Single;
			case .f64: return .Double;
			case .f80: return .X87Extended;
			case .f128: return .Quad;
			case .ppcf128: return .PPCDoubleDouble;
			default: Runtime.FatalError(scope $"{this} is not a floating point type");
			}
		}
	}

	public override void ToString(String strBuffer)
	{
		if (IsVector)
		{
			strBuffer.AppendF($"{IsScalableVector ? "nxv" : "v"}{Count}");
			Scalar.ToString(strBuffer);
			return;
		}
		if (IsInteger)
		{
			strBuffer.AppendF($"i{Bits}");
			return;
		}
		switch (Simple)
		{
		case .Other: strBuffer.Append("ch");
		case .Glue: strBuffer.Append("glue");
		default: Simple.ToString(strBuffer);
		}
	}
}

/// All types from one to another, for loops.
struct MVTRange : IEnumerator<MVT>
{
	int mNext;
	readonly int mLast;

	public static Self Integers => .(.cFirstInteger, .cLastInteger);
	public static Self Vectors => .(.cFirstVector, .cLastVector);
	public static Self FixedLengthVectors => .(.cFirstFixedlenVector, .cLastFixedlenVector);

	public this(MVT first, MVT last)
	{
		mNext = (int)first;
		mLast = (int)last;
	}

	public Self GetEnumerator() => this;
	/// From the last type to the first.
	public MVTReverseRange Reversed => .((MVT)mLast, (MVT)mNext);

	public Result<MVT> GetNext() mut
	{
		if (mNext > mLast)
			return .Err;
		return .Ok((MVT)mNext++);
	}
}

struct MVTReverseRange : IEnumerator<MVT>
{
	int mNext;
	readonly int mFirst;

	public this(MVT last, MVT first)
	{
		mNext = (int)last;
		mFirst = (int)first;
	}

	public Self GetEnumerator() => this;

	public Result<MVT> GetNext() mut
	{
		if (mNext < mFirst)
			return .Err;
		return .Ok((MVT)mNext--);
	}
}
