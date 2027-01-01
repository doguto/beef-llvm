// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/DebugInfo/CodeView/TypeIndex.h and llvm/lib/DebugInfo/CodeView/TypeIndex.cpp
using System;

namespace BeefLLVM.DebugInfo;

/// What a simple type is without regard to pointers.
enum SimpleTypeKind : uint32
{
	case None = 0;
	case Void = 3;
	case NotTranslated = 7;
	case HResult = 8;
	case SignedCharacter = 0x10;
	case UnsignedCharacter = 0x20;
	case NarrowCharacter = 0x70;
	case WideCharacter = 0x71;
	case Character16 = 0x7a;
	case Character32 = 0x7b;
	case Character8 = 0x7c;
	case SByte = 0x68;
	case Byte = 0x69;
	case Int16Short = 0x11;
	case UInt16Short = 0x21;
	case Int16 = 0x72;
	case UInt16 = 0x73;
	case Int32Long = 0x12;
	case UInt32Long = 0x22;
	case Int32 = 0x74;
	case UInt32 = 0x75;
	case Int64Quad = 0x13;
	case UInt64Quad = 0x23;
	case Int64 = 0x76;
	case UInt64 = 0x77;
	case Int128Oct = 0x14;
	case UInt128Oct = 0x24;
	case Int128 = 0x78;
	case UInt128 = 0x79;
	case Float16 = 0x46;
	case Float32 = 0x40;
	case Float32PartialPrecision = 0x45;
	case Float48 = 0x44;
	case Float64 = 0x41;
	case Float80 = 0x42;
	case Float128 = 0x43;
	case Complex16 = 0x56;
	case Complex32 = 0x50;
	case Complex64 = 0x51;
	case Complex80 = 0x52;
	case Complex128 = 0x53;
	case Boolean8 = 0x30;
	case Boolean16 = 0x31;
	case Boolean32 = 0x32;
	case Boolean64 = 0x33;
	case Boolean128 = 0x34;
}

/// The number of a type: of a record in the table, or, below cFirstNonSimple, a built-in type or a pointer to one.
struct TypeIndex : IHashable
{
	public const uint32 cFirstNonSimple = 0x1000;
	const uint32 cKindMask = 0xff, cModeMask = 0x700;
	/// How a simple type is pointed to.
	public const uint32 cDirect = 0, cNearPointer = 0x100, cNearPointer32 = 0x400, cNearPointer64 = 0x600;

	public uint32 mIndex;

	public this(uint32 index)
	{
		mIndex = index;
	}

	public this(SimpleTypeKind kind, uint32 mode = cDirect)
	{
		mIndex = (uint32)kind | mode;
	}

	public static TypeIndex None => .((uint32)0);
	public static TypeIndex Void => .(SimpleTypeKind.Void);
	public static TypeIndex NullptrT => .(SimpleTypeKind.Void, cNearPointer);

	public bool IsSimple => mIndex < cFirstNonSimple;
	public bool IsNone => mIndex == 0;
	public SimpleTypeKind SimpleKind => (.)(mIndex & cKindMask);
	public uint32 SimpleMode => mIndex & cModeMask;

	public int GetHashCode() => (int)mIndex;
	public static bool operator==(Self a, Self b) => a.mIndex == b.mIndex;

	/// The names end in "*", which is for the pointers.
	static (StringView name, SimpleTypeKind kind)[41] sNames = .(
		("void*", .Void), ("<not translated>*", .NotTranslated), ("HRESULT*", .HResult), ("signed char*", .SignedCharacter),
		("unsigned char*", .UnsignedCharacter), ("char*", .NarrowCharacter), ("wchar_t*", .WideCharacter), ("char16_t*", .Character16),
		("char32_t*", .Character32), ("char8_t*", .Character8), ("__int8*", .SByte), ("unsigned __int8*", .Byte), ("short*", .Int16Short),
		("unsigned short*", .UInt16Short), ("__int16*", .Int16), ("unsigned __int16*", .UInt16), ("long*", .Int32Long), ("unsigned long*", .UInt32Long),
		("int*", .Int32), ("unsigned*", .UInt32), ("__int64*", .Int64Quad), ("unsigned __int64*", .UInt64Quad), ("__int64*", .Int64),
		("unsigned __int64*", .UInt64), ("__int128*", .Int128), ("unsigned __int128*", .UInt128), ("__half*", .Float16), ("float*", .Float32),
		("float*", .Float32PartialPrecision), ("__float48*", .Float48), ("double*", .Float64), ("long double*", .Float80), ("__float128*", .Float128),
		("_Complex float*", .Complex32), ("_Complex double*", .Complex64), ("_Complex long double*", .Complex80), ("_Complex __float128*", .Complex128),
		("bool*", .Boolean8), ("__bool16*", .Boolean16), ("__bool32*", .Boolean32), ("__bool64*", .Boolean64));

	/// Of a simple type.
	public StringView SimpleName
	{
		get
		{
			if (IsNone)
				return "<no type>";
			if (this == NullptrT)
				return "std::nullptr_t";
			for (let entry in ref sNames)
			{
				if (entry.kind == SimpleKind)
					// We gloss over the distinction between near, far, 64, 32, etc, and just give a pointer type.
					return (SimpleMode == cDirect) ? entry.name.Substring(0, entry.name.Length - 1) : entry.name;
			}
			return "<unknown simple type>";
		}
	}
}
