// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/IR/Instructions.cpp (CastInst: which casts exist and which pairs fold into one)
using System;

namespace BeefLLVM.IR;

extension IRType
{
	public bool IsValidVectorElement => IsInteger || IsFloatingPoint || IsPointer || IsTargetExt;
}

extension Instruction
{
	/// In the order of the rows and columns of cCastResults.
	const Opcode[14] cCastOrder = .(.Trunc, .ZExt, .SExt, .FPToUI, .FPToSI, .UIToFP, .SIToFP, .FPTrunc, .FPExt, .PtrToInt, .PtrToAddr, .IntToPtr, .BitCast,
		.AddrSpaceCast);

	/// The case that applies to a first cast (row) followed by a second one (column).
	const uint8[14 * 14] cCastResults = .(
		  1,  0,  0, 99, 99,  0,  0, 99, 99, 99, 99,  0,  3,  0,	// Trunc
		  8,  1,  9, 99, 99,  2, 17, 99, 99, 99, 99,  2,  3,  0,	// ZExt
		  8,  0,  1, 99, 99,  0,  2, 99, 99, 99, 99,  0,  3,  0,	// SExt
		  0,  0,  0, 99, 99,  0,  0, 99, 99, 99, 99,  0,  3,  0,	// FPToUI
		  0,  0,  0, 99, 99,  0,  0, 99, 99, 99, 99,  0,  3,  0,	// FPToSI
		 99, 99, 99,  0,  0, 99, 99,  0,  0, 99, 99, 99,  4,  0,	// UIToFP
		 99, 99, 99,  0,  0, 99, 99,  0,  0, 99, 99, 99,  4,  0,	// SIToFP
		 99, 99, 99,  0,  0, 99, 99,  0,  0, 99, 99, 99,  4,  0,	// FPTrunc
		 99, 99, 99,  2,  2, 99, 99,  8,  2, 99, 99, 99,  4,  0,	// FPExt
		  1,  0,  0, 99, 99,  0,  0, 99, 99, 99, 99,  7,  3,  0,	// PtrToInt
		  0,  0,  0, 99, 99,  0,  0, 99, 99, 99, 99,  0,  3,  0,	// PtrToAddr
		 99, 99, 99, 99, 99, 99, 99, 99, 99, 11, 11, 99, 15,  0,	// IntToPtr
		  5,  5,  5,  0,  0,  5,  5,  0,  0, 16, 16,  5,  1, 14,	// BitCast
		  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, 13, 12	// AddrSpaceCast
	);

	static int CastIndex(Opcode opcode)
	{
		for (int i < cCastOrder.Count)
		{
			if (cCastOrder[i] == opcode)
				return i;
		}
		Runtime.FatalError("not a cast");
	}

	/// The cast that does what first and then second do, or null.
	public static Opcode? IsEliminableCastPair(Opcode first, Opcode second, IRType srcTy, IRType midTy, IRType dstTy, DataLayout layout)
	{
		// If either of the casts are a bitcast from scalar to vector, disallow the merging. However, any pair of bitcasts are
		// allowed.
		if (((first == .BitCast) != (second == .BitCast)) && (((first == .BitCast) && (srcTy.IsVector != midTy.IsVector)) ||
			((second == .BitCast) && (midTy.IsVector != dstTy.IsVector))))
			return null;

		int srcSize = srcTy.ScalarSizeInBits, dstSize = dstTy.ScalarSizeInBits;
		switch (cCastResults[CastIndex(first) * 14 + CastIndex(second)])
		{
		case 1, 13, 15: return first;
		case 2, 16: return second;
		case 3:
			// No-op cast in second op implies firstOp as long as the DestTy is integer and we are not converting between a vector
			// and a non-vector type.
			return (!srcTy.IsVector && dstTy.IsInteger) ? first : null;
		case 4:
			// No-op cast in second op implies firstOp as long as the DestTy matches MidTy.
			return (dstTy == midTy) ? first : null;
		case 5:
			// No-op cast in first op implies secondOp as long as the SrcTy is an integer.
			return srcTy.IsInteger ? second : null;
		case 7:
			// Cannot simplify if address spaces are different, or if the intermediate integer is smaller than the pointer.
			return ((srcTy == dstTy) && (midTy.ScalarSizeInBits >= layout.PointerBits(srcTy.AddressSpace))) ? .BitCast : null;
		case 8:
			// ext, trunc -> bitcast,    if the SrcTy and DstTy are the same
			// ext, trunc -> ext,        if sizeof(SrcTy) < sizeof(DstTy)
			// ext, trunc -> trunc,      if sizeof(SrcTy) > sizeof(DstTy)
			if (srcTy == dstTy)
				return .BitCast;
			if (srcSize == dstSize)
				return null;
			return (srcSize < dstSize) ? first : second;
		case 9:
			// zext, sext -> zext, because sext can't sign extend after zext
			return .ZExt;
		case 11:
			// inttoptr, ptrtoint/ptrtoaddr -> integer cast
			int midSize = (second == .PtrToAddr) ? layout.IndexBits(midTy.AddressSpace) : layout.PointerBits(midTy.AddressSpace);
			// If the middle size is smaller than both source and destination, an additional masking operation would be required.
			if ((midSize < srcSize) && (midSize < dstSize))
				return null;
			return (dstSize < srcSize) ? .Trunc : (dstSize > srcSize) ? .ZExt : .BitCast;
		case 12:
			return (srcTy.AddressSpace != dstTy.AddressSpace) ? .AddrSpaceCast : .BitCast;
		case 14: return .AddrSpaceCast;
		case 17:
			// (sitofp (zext x)) -> (uitofp x)
			return .UIToFP;
		default: return null;
		}
	}

	/// Whether a bitcast instruction can convert between the two.
	public static bool IsBitCastable(IRType from, IRType to)
	{
		if (!from.IsFirstClass || !to.IsFirstClass)
			return false;
		if (from == to)
			return true;
		var from, to;
		if (from.IsVector && to.IsVector && (from.ElementCount == to.ElementCount))
		{
			from = from.ElementType;
			to = to.ElementType;
		}
		if (from.IsPointer && to.IsPointer)
			return from.AddressSpace == to.AddressSpace;
		// Zero for pointers, also in vectors.
		int fromBits = from.PrimitiveSizeInBits, toBits = to.PrimitiveSizeInBits;
		return (fromBits != 0) && (fromBits == toBits) && (from.IsScalableVector == to.IsScalableVector);
	}

	/// The same with ptrtoint and inttoptr casts that do not change bits.
	public static bool IsBitOrNoopPointerCastable(IRType from, IRType to, DataLayout layout)
	{
		if (from.IsPointer && to.IsInteger)
			return (to.BitWidth == layout.PointerBits(from.AddressSpace)) && !layout.IsNonIntegralPointerType(from);
		if (to.IsPointer && from.IsInteger)
			return (from.BitWidth == layout.PointerBits(to.AddressSpace)) && !layout.IsNonIntegralPointerType(to);
		return IsBitCastable(from, to);
	}

	/// The cast changes no bits.
	public static bool IsNoopCast(Opcode opcode, IRType from, IRType to, DataLayout layout)
	{
		switch (opcode)
		{
		case .BitCast: return true;
		case .PtrToInt: return to.ScalarSizeInBits == layout.PointerBits(from.AddressSpace);
		case .PtrToAddr: return to.ScalarSizeInBits == layout.IndexBits(from.AddressSpace);
		case .IntToPtr: return from.ScalarSizeInBits == layout.PointerBits(to.AddressSpace);
		default: return false;
		}
	}
}

extension IRType
{
	/// Floating point numbers, also in vectors, arrays and structs of the same type throughout.
	public bool IsSupportedFloatingPoint
	{
		get
		{
			var type = this;
			while (type.IsArray)
				type = type.ElementType;
			if (type.IsStruct && type.mLiteral && !type.mContained.IsEmpty)
			{
				for (let field in type.mContained)
				{
					if (field != type.mContained[0])
						return false;
				}
				type = type.mContained[0];
			}
			return type.IsFPOrFPVector;
		}
	}
}
