// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ShuffleDecodeConstantPool.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

extension X86ShuffleDecode
{

	public static bool ExtractConstantMask(Constant c, int maskEltSizeInBits, ref APInt undefElts, List<uint64> rawMask)
	{
		// It is not an error for shuffle masks to not be a vector of
		// MaskEltSizeInBits because the constant pool uniques constants by their
		// bit representation.
		// e.g. the following take up the same space in the constant pool:
		//   i128 -170141183420855150465331762880109871104
		//   <2 x i64> <i64 -9223372034707292160, i64 -9223372034707292160>
		//   <4 x i32> <i32 -2147483648, i32 -2147483648,
		//              i32 -2147483648, i32 -2147483648>
		let cstTy = c.mType;
		if (!cstTy.IsVector)
			return false;
		let cstEltTy = cstTy.ElementType;
		if (!cstEltTy.IsInteger)
			return false;
		int cstSizeInBits = cstTy.PrimitiveSizeInBits;
		let cstEltSizeInBits = cstEltTy.PrimitiveSizeInBits;
		let numCstElts = cstSizeInBits / cstEltSizeInBits;
		int numMaskElts = cstSizeInBits / maskEltSizeInBits;
		undefElts = APInt(numMaskElts, 0);
		rawMask.Resize(numMaskElts, 0);
		// Fast path - if the constants match the mask size then copy direct.
		if (maskEltSizeInBits == cstEltSizeInBits)
		{
			for (int i = 0; i != numMaskElts; i++)
			{
				let cOp = c.GetAggregateElement(i);
				if ((cOp == null) || (!(cOp is UndefValue) && !(cOp is ConstantInt)))
					return false;
				if (cOp is UndefValue)
				{
					undefElts.SetBit(i);
					rawMask[i] = 0;
					continue;
				}
				let elt = (ConstantInt)cOp;
				rawMask[i] = elt.mValue.ZExtValue;
			}
			return true;
		}
		// Extract all the undef/constant element data and pack into single bitsets.
		var undefBits = APInt(cstSizeInBits, 0);
		var maskBits = APInt(cstSizeInBits, 0);
		for (int i = 0; i != numCstElts; i++)
		{
			let cOp = c.GetAggregateElement(i);
			if ((cOp == null) || (!(cOp is UndefValue) && !(cOp is ConstantInt)))
				return false;
			int bitOffset = i * cstEltSizeInBits;
			if (cOp is UndefValue)
			{
				undefBits.SetBits(bitOffset, bitOffset + cstEltSizeInBits);
				continue;
			}
			maskBits.InsertBits(((ConstantInt)cOp).mValue, bitOffset);
		}
		// Now extract the undef/constant bit data into the raw shuffle masks.
		for (int i = 0; i != numMaskElts; i++)
		{
			int bitOffset = i * maskEltSizeInBits;
			let eltUndef = undefBits.Extract(maskEltSizeInBits, bitOffset);
			// Only treat the element as UNDEF if all bits are UNDEF, otherwise
			// treat it as zero.
			if (eltUndef.IsAllOnes)
			{
				undefElts.SetBit(i);
				rawMask[i] = 0;
				continue;
			}
			let eltBits = maskBits.Extract(maskEltSizeInBits, bitOffset);
			rawMask[i] = eltBits.ZExtValue;
		}
		return true;
	}

	public static void DecodePSHUFBMask(Constant c, int width, List<int32> shuffleMask)
	{
		// The shuffle mask requires a byte vector.
		APInt undefElts = default;
		let rawMask = scope List<uint64>();
		if (!ExtractConstantMask(c, 8, ref undefElts, rawMask))
			return;
		int numElts = width / 8;
		for (int i = 0; i != numElts; i++)
		{
			if (undefElts[i])
			{
				shuffleMask.Add(cSentinelUndef);
				continue;
			}
			let element = rawMask[i];
			// If the high bit (7) of the byte is set, the element is zeroed.
			if ((element & ((uint64)1 << 7)) != 0)
				shuffleMask.Add(cSentinelZero);
			else
			{
				// For AVX vectors with 32 bytes the base of the shuffle is the 16-byte
				// lane of the vector we're inside.
				int baseValue = i & ~0xf;
				// Only the least significant 4 bits of the byte are used.
				int index = (int)((uint64)baseValue + (element & 0xf));
				shuffleMask.Add((.)index);
			}
		}
	}

	public static void DecodeVPERMILPMask(Constant c, int elSize, int width, List<int32> shuffleMask)
	{
		// The shuffle mask requires elements the same size as the target.
		APInt undefElts = default;
		let rawMask = scope List<uint64>();
		if (!ExtractConstantMask(c, elSize, ref undefElts, rawMask))
			return;
		int numElts = width / elSize;
		int numEltsPerLane = 128 / elSize;
		for (int i = 0; i != numElts; i++)
		{
			if (undefElts[i])
			{
				shuffleMask.Add(cSentinelUndef);
				continue;
			}
			int index = i & ~(numEltsPerLane - 1);
			let element = rawMask[i];
			if (elSize == 64)
				index += (int)((element >> 1) & 0x1);
			else
				index += (int)(element & 0x3);
			shuffleMask.Add((.)index);
		}
	}

	public static void DecodeVPERMIL2PMask(Constant c, int m2z, int elSize, int width, List<int32> shuffleMask)
	{
		// The shuffle mask requires elements the same size as the target.
		APInt undefElts = default;
		let rawMask = scope List<uint64>();
		if (!ExtractConstantMask(c, elSize, ref undefElts, rawMask))
			return;
		int numElts = width / elSize;
		int numEltsPerLane = 128 / elSize;
		for (int i = 0; i != numElts; i++)
		{
			if (undefElts[i])
			{
				shuffleMask.Add(cSentinelUndef);
				continue;
			}
			// VPERMIL2 Operation.
			// Bits[3] - Match Bit.
			// Bits[2:1] - (Per Lane) PD Shuffle Mask.
			// Bits[2:0] - (Per Lane) PS Shuffle Mask.
			let selector = rawMask[i];
			int matchBit = (int)((selector >> 3) & 0x1);
			// M2Z[0:1]     MatchBit
			//   0Xb           X        Source selected by Selector index.
			//   10b           0        Source selected by Selector index.
			//   10b           1        Zero.
			//   11b           0        Zero.
			//   11b           1        Source selected by Selector index.
			if (((m2z & 0x2) != 0) && (matchBit != (m2z & 0x1)))
			{
				shuffleMask.Add(cSentinelZero);
				continue;
			}
			int index = i & ~(numEltsPerLane - 1);
			if (elSize == 64)
				index += (int)((selector >> 1) & 0x1);
			else
				index += (int)(selector & 0x3);
			int src = (int)((selector >> 2) & 0x1);
			index += src * numElts;
			shuffleMask.Add((.)index);
		}
	}

	public static void DecodeVPPERMMask(Constant c, int width, List<int32> shuffleMask)
	{
		// The shuffle mask requires a byte vector.
		APInt undefElts = default;
		let rawMask = scope List<uint64>();
		if (!ExtractConstantMask(c, 8, ref undefElts, rawMask))
			return;
		int numElts = width / 8;
		for (int i = 0; i != numElts; i++)
		{
			if (undefElts[i])
			{
				shuffleMask.Add(cSentinelUndef);
				continue;
			}
			// VPPERM Operation
			// Bits[4:0] - Byte Index (0 - 31)
			// Bits[7:5] - Permute Operation
			// Permute Operation:
			// 0 - Source byte (no logical operation).
			// 1 - Invert source byte.
			// 2 - Bit reverse of source byte.
			// 3 - Bit reverse of inverted source byte.
			// 4 - 00h (zero - fill).
			// 5 - FFh (ones - fill).
			// 6 - Most significant bit of source byte replicated in all bit positions.
			// 7 - Invert most significant bit of source byte and replicate in all bit
			// positions.
			let element = rawMask[i];
			uint64 index = element & 0x1F;
			uint64 permuteOp = (element >> 5) & 0x7;
			if (permuteOp == 4)
			{
				shuffleMask.Add(cSentinelZero);
				continue;
			}
			if (permuteOp != 0)
			{
				shuffleMask.Clear();
				return;
			}
			shuffleMask.Add((.)index);
		}
	}
}
