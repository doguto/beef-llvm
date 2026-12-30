// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGenTypes/MachineValueType.h and llvm/include/llvm/CodeGen/ValueTypes.h
using System;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// A value type as instruction selection sees it: numbers and fixed-size vectors of numbers. The value holds the bits of
/// an element, its kind and the number of elements, so any type can be written, with or without a name below.
enum MVT : uint64
{
	case Other = 0;

	case i1 = 1, i8 = 8, i16 = 16, i32 = 32, i64 = 64, i128 = 128;
	case f16 = cFloat | 16, bf16 = cBrain | 16, f32 = cFloat | 32, f64 = cFloat | 64, f80 = cFloat | 80, f128 = cFloat | 128, ppcf128 = cBrain | 128;

	case v1i1 = cCount | 1, v2i1 = 2 * cCount | 1, v4i1 = 4 * cCount | 1, v8i1 = 8 * cCount | 1, v16i1 = 16 * cCount | 1, v32i1 = 32 * cCount | 1, v64i1 = 64 * cCount | 1;
	case v2i8 = 2 * cCount | 8, v4i8 = 4 * cCount | 8, v8i8 = 8 * cCount | 8, v16i8 = 16 * cCount | 8, v32i8 = 32 * cCount | 8, v64i8 = 64 * cCount | 8;
	case v2i16 = 2 * cCount | 16, v4i16 = 4 * cCount | 16, v8i16 = 8 * cCount | 16, v16i16 = 16 * cCount | 16, v32i16 = 32 * cCount | 16;
	case v2i32 = 2 * cCount | 32, v4i32 = 4 * cCount | 32, v8i32 = 8 * cCount | 32, v16i32 = 16 * cCount | 32;
	case v2i64 = 2 * cCount | 64, v4i64 = 4 * cCount | 64, v8i64 = 8 * cCount | 64, v16i64 = 16 * cCount | 64;
	case v4f16 = 4 * cCount | cFloat | 16, v8f16 = 8 * cCount | cFloat | 16, v16f16 = 16 * cCount | cFloat | 16, v32f16 = 32 * cCount | cFloat | 16;
	case v8bf16 = 8 * cCount | cBrain | 16, v16bf16 = 16 * cCount | cBrain | 16, v32bf16 = 32 * cCount | cBrain | 16;
	case v2f32 = 2 * cCount | cFloat | 32, v4f32 = 4 * cCount | cFloat | 32, v8f32 = 8 * cCount | cFloat | 32, v16f32 = 16 * cCount | cFloat | 32,
		v32f32 = 32 * cCount | cFloat | 32, v64f32 = 64 * cCount | cFloat | 32;
	case v2f64 = 2 * cCount | cFloat | 64, v4f64 = 4 * cCount | cFloat | 64, v8f64 = 8 * cCount | cFloat | 64, v16f64 = 16 * cCount | cFloat | 64,
		v32f64 = 32 * cCount | cFloat | 64, v64f64 = 64 * cCount | cFloat | 64;

	const uint64 cFloat = 1 << 24;
	/// bfloat, and the odd one among the 128-bit types.
	const uint64 cBrain = 1 << 25;
	const uint64 cBits = cFloat - 1;
	const int cCountShift = 26;
	const uint64 cCount = 1 << 26;

	public static Self Integer(int bits) => (.)(uint64)bits;
	/// The element type of a scalar is the scalar. There are vectors of one element.
	public static Self Vector(Self element, int count) => (.)(((uint64)count << cCountShift) | (uint64)element);

	/// The type of a value in IR, with pointers as integers. Other for what is not a number or a fixed-size vector.
	public static Self Of(IRType type, DataLayout layout)
	{
		let scalar = type.ScalarType;
		Self element;
		switch (scalar.mKind)
		{
		case .Integer: element = Integer(scalar.BitWidth);
		case .Pointer: element = Integer(layout.PointerBits(scalar.AddressSpace));
		case .Half: element = .f16;
		case .BFloat: element = .bf16;
		case .Float: element = .f32;
		case .Double: element = .f64;
		case .X86FP80: element = .f80;
		case .FP128: element = .f128;
		case .PPCFP128: element = .ppcf128;
		default: return .Other;
		}
		if (type.IsScalableVector)
			return .Other;
		return type.IsVector ? Vector(element, (int)type.NumElements) : element;
	}

	public bool IsVector => ((uint64)this >> cCountShift) != 0;
	/// Of a vector.
	public int Count => (int)((uint64)this >> cCountShift);
	public Self Scalar => (.)((uint64)this & (cCount - 1));
	public int ScalarBits => (int)((uint64)this & cBits);
	public int Bits => ScalarBits * Math.Max(Count, 1);
	public bool IsFloat => ((uint64)this & (cFloat | cBrain)) != 0;
	public bool IsInteger => !IsFloat && (this != .Other);
	public bool IsScalarInteger => IsInteger && !IsVector;
	public bool Is128Bit => Bits == 128;
}
