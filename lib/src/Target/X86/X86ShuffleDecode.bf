// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/MCTargetDesc/X86ShuffleDecode.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

static class X86ShuffleDecode
{
	/// Special values in masks: any element and an element of zeros.
	public const int32 cSentinelUndef = -1;
	public const int32 cSentinelZero = -2;

	static void AddRepeated(List<int32> shuffleMask, int count, int32 value)
	{
		for (int i < count)
			shuffleMask.Add(value);
	}

	public static void DecodeINSERTPSMask(int imm, List<int32> shuffleMask, bool srcIsMem)
	{
		// Defaults the copying the dest value.
		shuffleMask.Add(0);
		shuffleMask.Add(1);
		shuffleMask.Add(2);
		shuffleMask.Add(3);
		// Decode the immediate.
		int zMask = imm & 15;
		int countD = (imm >> 4) & 3;
		int countS = srcIsMem ? 0 : ((imm >> 6) & 3);
		// CountS selects which input element to use.
		int inVal = 4 + countS;
		// CountD specifies which element of destination to update.
		shuffleMask[countD] = (.)inVal;
		// ZMask zaps values, potentially overriding the CountD elt.
		if ((zMask & 1) != 0)
			shuffleMask[0] = cSentinelZero;
		if ((zMask & 2) != 0)
			shuffleMask[1] = cSentinelZero;
		if ((zMask & 4) != 0)
			shuffleMask[2] = cSentinelZero;
		if ((zMask & 8) != 0)
			shuffleMask[3] = cSentinelZero;
	}

	public static void DecodeInsertElementMask(int numElts, int idx, int len, List<int32> shuffleMask)
	{
		for (int i = 0; i != numElts; i++)
			shuffleMask.Add((.)i);
		for (int i = 0; i != len; i++)
			shuffleMask[idx + i] = (.)(numElts + i);
	}

	/// <3,1> or <6,7,2,3>
	public static void DecodeMOVHLPSMask(int nElts, List<int32> shuffleMask)
	{
		for (int i = nElts / 2; i != nElts; i++)
			shuffleMask.Add((.)(nElts + i));
		for (int i = nElts / 2; i != nElts; i++)
			shuffleMask.Add((.)i);
	}

	/// <0,2> or <0,1,4,5>
	public static void DecodeMOVLHPSMask(int nElts, List<int32> shuffleMask)
	{
		for (int i = 0; i != (nElts / 2); i++)
			shuffleMask.Add((.)i);
		for (int i = 0; i != (nElts / 2); i++)
			shuffleMask.Add((.)(nElts + i));
	}

	public static void DecodeMOVSLDUPMask(int numElts, List<int32> shuffleMask)
	{
		int e = numElts / 2;
		for (int i = 0; i < e; i++)
		{
			shuffleMask.Add((.)(2 * i));
			shuffleMask.Add((.)(2 * i));
		}
	}

	public static void DecodeMOVSHDUPMask(int numElts, List<int32> shuffleMask)
	{
		int e = numElts / 2;
		for (int i = 0; i < e; i++)
		{
			shuffleMask.Add((.)((2 * i) + 1));
			shuffleMask.Add((.)((2 * i) + 1));
		}
	}

	public static void DecodeMOVDDUPMask(int numElts, List<int32> shuffleMask)
	{
		int numLaneElts = 2;
		for (int l = 0; l < numElts; l += numLaneElts)
		{
			for (int i = 0; i < numLaneElts; i++)
				shuffleMask.Add((.)l);
		}
	}

	public static void DecodePSLLDQMask(int numElts, int imm, List<int32> shuffleMask)
	{
		int numLaneElts = 16;
		for (int l = 0; l < numElts; l += numLaneElts)
		{
			for (int i = 0; i < numLaneElts; i++)
			{
				int m = cSentinelZero;
				if (i >= imm)
					m = (i - imm) + l;
				shuffleMask.Add((.)m);
			}
		}
	}

	public static void DecodePSRLDQMask(int numElts, int imm, List<int32> shuffleMask)
	{
		int numLaneElts = 16;
		for (int l = 0; l < numElts; l += numLaneElts)
		{
			for (int i = 0; i < numLaneElts; i++)
			{
				int baseValue = i + imm;
				int m = baseValue + l;
				if (baseValue >= numLaneElts)
					m = cSentinelZero;
				shuffleMask.Add((.)m);
			}
		}
	}

	public static void DecodePALIGNRMask(int numElts, int imm, List<int32> shuffleMask)
	{
		int numLaneElts = 16;
		for (int l = 0; l != numElts; l += numLaneElts)
		{
			for (int i = 0; i != numLaneElts; i++)
			{
				int baseValue = i + imm;
				// if i+imm is out of this lane then we actually need the other source
				if (baseValue >= numLaneElts)
					baseValue += numElts - numLaneElts;
				shuffleMask.Add((.)(baseValue + l));
			}
		}
	}

	public static void DecodeVALIGNMask(int numElts, int imm, List<int32> shuffleMask)
	{
		var imm;
		// Not all bits of the immediate are used so mask it.
		imm = imm & (numElts - 1);
		for (int i = 0; i != numElts; i++)
			shuffleMask.Add((.)(i + imm));
	}

	public static void DecodePSHUFMask(int numElts, int scalarBits, int imm, List<int32> shuffleMask)
	{
		int size = numElts * scalarBits;
		int numLanes = size / 128;
		if (numLanes == 0)
			numLanes = 1;
		// Handle MMX
		int numLaneElts = numElts / numLanes;
		int splatImm = (imm & 0xff) * 0x01010101;
		for (int l = 0; l != numElts; l += numLaneElts)
		{
			for (int i = 0; i != numLaneElts; i++)
			{
				shuffleMask.Add((.)((splatImm % numLaneElts) + l));
				splatImm /= numLaneElts;
			}
		}
	}

	public static void DecodePSHUFHWMask(int numElts, int imm, List<int32> shuffleMask)
	{
		for (int l = 0; l != numElts; l += 8)
		{
			var newImm = imm;
			for (int i = 0; i != 4; i++)
				shuffleMask.Add((.)(l + i));
			for (int i = 4; i != 8; i++)
			{
				shuffleMask.Add((.)((l + 4) + (newImm & 3)));
				newImm >>= 2;
			}
		}
	}

	public static void DecodePSHUFLWMask(int numElts, int imm, List<int32> shuffleMask)
	{
		for (int l = 0; l != numElts; l += 8)
		{
			var newImm = imm;
			for (int i = 0; i != 4; i++)
			{
				shuffleMask.Add((.)(l + (newImm & 3)));
				newImm >>= 2;
			}
			for (int i = 4; i != 8; i++)
				shuffleMask.Add((.)(l + i));
		}
	}

	public static void DecodePSWAPMask(int numElts, List<int32> shuffleMask)
	{
		int numHalfElts = numElts / 2;
		for (int l = 0; l != numHalfElts; l++)
			shuffleMask.Add((.)(l + numHalfElts));
		for (int h = 0; h != numHalfElts; h++)
			shuffleMask.Add((.)h);
	}

	public static void DecodeSHUFPMask(int numElts, int scalarBits, int imm, List<int32> shuffleMask)
	{
		int numLaneElts = 128 / scalarBits;
		var newImm = imm;
		for (int l = 0; l != numElts; l += numLaneElts)
		{
			// each half of a lane comes from different source
			for (int s = 0; s != (numElts * 2); s += numElts)
			{
				for (int i = 0; i != (numLaneElts / 2); i++)
				{
					shuffleMask.Add((.)(((newImm % numLaneElts) + s) + l));
					newImm /= numLaneElts;
				}
			}
			if (numLaneElts == 4)
				newImm = imm;
			// reload imm
		}
	}

	public static void DecodeUNPCKHMask(int numElts, int scalarBits, List<int32> shuffleMask)
	{
		// Handle 128 and 256-bit vector lengths. AVX defines UNPCK* to operate
		// independently on 128-bit lanes.
		int numLanes = (numElts * scalarBits) / 128;
		if (numLanes == 0)
			numLanes = 1;
		// Handle MMX
		int numLaneElts = numElts / numLanes;
		for (int l = 0; l != numElts; l += numLaneElts)
		{
			int e = l + numLaneElts;
			for (int i = l + (numLaneElts / 2); i != e; i++)
			{
				shuffleMask.Add((.)i);
				// Reads from dest/src1
				shuffleMask.Add((.)(i + numElts));
				// Reads from src/src2
			}
		}
	}

	public static void DecodeUNPCKLMask(int numElts, int scalarBits, List<int32> shuffleMask)
	{
		// Handle 128 and 256-bit vector lengths. AVX defines UNPCK* to operate
		// independently on 128-bit lanes.
		int numLanes = (numElts * scalarBits) / 128;
		if (numLanes == 0)
			numLanes = 1;
		// Handle MMX
		int numLaneElts = numElts / numLanes;
		for (int l = 0; l != numElts; l += numLaneElts)
		{
			int e = l + (numLaneElts / 2);
			for (var i = l; i != e; i++)
			{
				shuffleMask.Add((.)i);
				// Reads from dest/src1
				shuffleMask.Add((.)(i + numElts));
				// Reads from src/src2
			}
		}
	}

	public static void DecodeVectorBroadcast(int numElts, List<int32> shuffleMask)
	{
		AddRepeated(shuffleMask, numElts, 0);
	}

	public static void DecodeSubVectorBroadcast(int dstNumElts, int srcNumElts, List<int32> shuffleMask)
	{
		int scale = dstNumElts / srcNumElts;
		for (int i = 0; i != scale; i++)
		{
			for (int j = 0; j != srcNumElts; j++)
				shuffleMask.Add((.)j);
		}
	}

	public static void DecodeVSHUF64x2FamilyMask(int numElts, int scalarSize, int imm, List<int32> shuffleMask)
	{
		var imm;
		int numElementsInLane = 128 / scalarSize;
		int numLanes = numElts / numElementsInLane;
		for (int l = 0; l != numElts; l += numElementsInLane)
		{
			int index = (imm % numLanes) * numElementsInLane;
			imm /= numLanes;
			// Discard the bits we just used.
			// We actually need the other source.
			if (l >= (numElts / 2))
				index += numElts;
			for (int i = 0; i != numElementsInLane; i++)
				shuffleMask.Add((.)(index + i));
		}
	}

	public static void DecodeVPERM2X128Mask(int numElts, int imm, List<int32> shuffleMask)
	{
		int halfSize = numElts / 2;
		for (int l = 0; l != 2; l++)
		{
			int halfMask = imm >> (l * 4);
			int halfBegin = (halfMask & 0x3) * halfSize;
			int e = halfBegin + halfSize;
			for (var i = halfBegin; i != e; i++)
				shuffleMask.Add((.)(((halfMask & 8) != 0) ? cSentinelZero : i));
		}
	}

	public static void DecodePSHUFBMask(Span<uint64> rawMask, APInt undefElts, List<int32> shuffleMask)
	{
		let e = rawMask.Count;
		for (int i = 0; i < e; i++)
		{
			let m = rawMask[i];
			if (undefElts[i])
			{
				shuffleMask.Add(cSentinelUndef);
				continue;
			}
			// For 256/512-bit vectors the base of the shuffle is the 128-bit
			// subvector we're inside.
			int baseValue = (i / 16) * 16;
			// If the high bit (7) of the byte is set, the element is zeroed.
			if ((m & ((uint64)1 << 7)) != 0)
				shuffleMask.Add(cSentinelZero);
			else
			{
				// Only the least significant 4 bits of the byte are used.
				int index = (int)((uint64)baseValue + (m & 0xf));
				shuffleMask.Add((.)index);
			}
		}
	}

	public static void DecodeBLENDMask(int numElts, int imm, List<int32> shuffleMask)
	{
		for (int i = 0; i < numElts; i++)
		{
			// If there are more than 8 elements in the vector, then any immediate blend
			// mask wraps around.
			int bit = i % 8;
			shuffleMask.Add((.)((((imm >> bit) & 1) != 0) ? (numElts + i) : i));
		}
	}

	public static void DecodeVPPERMMask(Span<uint64> rawMask, APInt undefElts, List<int32> shuffleMask)
	{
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
		// 7 - Invert most significant bit of source byte and replicate in all bit positions.
		let e = rawMask.Count;
		for (int i = 0; i < e; i++)
		{
			if (undefElts[i])
			{
				shuffleMask.Add(cSentinelUndef);
				continue;
			}
			let m = rawMask[i];
			uint64 permuteOp = (m >> 5) & 0x7;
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
			uint64 index = m & 0x1F;
			shuffleMask.Add((.)index);
		}
	}

	public static void DecodeVPERMMask(int numElts, int imm, List<int32> shuffleMask)
	{
		for (int l = 0; l != numElts; l += 4)
		{
			for (int i = 0; i != 4; i++)
				shuffleMask.Add((.)(l + ((imm >> (2 * i)) & 3)));
		}
	}

	public static void DecodeZeroExtendMask(int srcScalarBits, int dstScalarBits, int numDstElts, bool isAnyExtend, List<int32> shuffleMask)
	{
		int scale = dstScalarBits / srcScalarBits;
		int32 sentinel = isAnyExtend ? cSentinelUndef : cSentinelZero;
		for (int i < numDstElts)
		{
			shuffleMask.Add((.)i);
			AddRepeated(shuffleMask, (scale - 1), sentinel);
		}
	}

	public static void DecodeZeroMoveLowMask(int numElts, List<int32> shuffleMask)
	{
		shuffleMask.Add(0);
		AddRepeated(shuffleMask, (numElts - 1), cSentinelZero);
	}

	public static void DecodeScalarMoveMask(int numElts, bool isLoad, List<int32> shuffleMask)
	{
		// First element comes from the first element of second source.
		// Remaining elements: Load zero extends / Move copies from first source.
		shuffleMask.Add((.)numElts);
		for (int i = 1; i < numElts; i++)
			shuffleMask.Add((.)(isLoad ? cSentinelZero : i));
	}

	public static void DecodeEXTRQIMask(int numElts, int eltSize, int len, int idx, List<int32> shuffleMask)
	{
		var len;
		var idx;
		int halfElts = numElts / 2;
		// Only the bottom 6 bits are valid for each immediate.
		len &= 0x3F;
		idx &= 0x3F;
		// We can only decode this bit extraction instruction as a shuffle if both the
		// length and index work with whole elements.
		if ((0 != (len % eltSize)) || (0 != (idx % eltSize)))
			return;
		// A length of zero is equivalent to a bit length of 64.
		if (len == 0)
			len = 64;
		// If the length + index exceeds the bottom 64 bits the result is undefined.
		if ((len + idx) > 64)
		{
			AddRepeated(shuffleMask, numElts, cSentinelUndef);
			return;
		}
		// Convert index and index to work with elements.
		len /= eltSize;
		idx /= eltSize;
		// EXTRQ: Extract Len elements starting from Idx. Zero pad the remaining
		// elements of the lower 64-bits. The upper 64-bits are undefined.
		for (int i = 0; i != len; i++)
			shuffleMask.Add((.)(i + idx));
		for (var i = len; i != halfElts; i++)
			shuffleMask.Add(cSentinelZero);
		for (var i = halfElts; i != numElts; i++)
			shuffleMask.Add(cSentinelUndef);
	}

	public static void DecodeINSERTQIMask(int numElts, int eltSize, int len, int idx, List<int32> shuffleMask)
	{
		var len;
		var idx;
		int halfElts = numElts / 2;
		// Only the bottom 6 bits are valid for each immediate.
		len &= 0x3F;
		idx &= 0x3F;
		// We can only decode this bit insertion instruction as a shuffle if both the
		// length and index work with whole elements.
		if ((0 != (len % eltSize)) || (0 != (idx % eltSize)))
			return;
		// A length of zero is equivalent to a bit length of 64.
		if (len == 0)
			len = 64;
		// If the length + index exceeds the bottom 64 bits the result is undefined.
		if ((len + idx) > 64)
		{
			AddRepeated(shuffleMask, numElts, cSentinelUndef);
			return;
		}
		// Convert index and index to work with elements.
		len /= eltSize;
		idx /= eltSize;
		// INSERTQ: Extract lowest Len elements from lower half of second source and
		// insert over first source starting at Idx element. The upper 64-bits are
		// undefined.
		for (int i = 0; i != idx; i++)
			shuffleMask.Add((.)i);
		for (int i = 0; i != len; i++)
			shuffleMask.Add((.)(i + numElts));
		for (int i = idx + len; i != halfElts; i++)
			shuffleMask.Add((.)i);
		for (var i = halfElts; i != numElts; i++)
			shuffleMask.Add(cSentinelUndef);
	}

	public static void DecodeVPERMILPMask(int numElts, int scalarBits, Span<uint64> rawMask, APInt undefElts, List<int32> shuffleMask)
	{
		int vecSize = numElts * scalarBits;
		int numLanes = vecSize / 128;
		int numEltsPerLane = numElts / numLanes;
		let e = rawMask.Count;
		for (int i = 0; i < e; i++)
		{
			if (undefElts[i])
			{
				shuffleMask.Add(cSentinelUndef);
				continue;
			}
			var m = rawMask[i];
			m = (scalarBits == 64) ? ((m >> 1) & 0x1) : (m & 0x3);
			int laneOffset = i & ~(numEltsPerLane - 1);
			shuffleMask.Add((.)((uint64)laneOffset + m));
		}
	}

	public static void DecodeVPERMIL2PMask(int numElts, int scalarBits, int m2z, Span<uint64> rawMask, APInt undefElts, List<int32> shuffleMask)
	{
		int vecSize = numElts * scalarBits;
		int numLanes = vecSize / 128;
		int numEltsPerLane = numElts / numLanes;
		let e = rawMask.Count;
		for (int i = 0; i < e; i++)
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
			if (scalarBits == 64)
				index += (int)((selector >> 1) & 0x1);
			else
				index += (int)(selector & 0x3);
			int src = (int)((selector >> 2) & 0x1);
			index += src * numElts;
			shuffleMask.Add((.)index);
		}
	}

	public static void DecodeVPERMVMask(Span<uint64> rawMask, APInt undefElts, List<int32> shuffleMask)
	{
		uint64 eltMaskSize = (uint64)(rawMask.Count - 1);
		let e = rawMask.Count;
		for (int i = 0; i != e; i++)
		{
			if (undefElts[i])
			{
				shuffleMask.Add(cSentinelUndef);
				continue;
			}
			var m = rawMask[i];
			m &= eltMaskSize;
			shuffleMask.Add((.)m);
		}
	}

	public static void DecodeVPERMV3Mask(Span<uint64> rawMask, APInt undefElts, List<int32> shuffleMask)
	{
		uint64 eltMaskSize = (uint64)((rawMask.Count * 2) - 1);
		let e = rawMask.Count;
		for (int i = 0; i != e; i++)
		{
			if (undefElts[i])
			{
				shuffleMask.Add(cSentinelUndef);
				continue;
			}
			var m = rawMask[i];
			m &= eltMaskSize;
			shuffleMask.Add((.)m);
		}
	}
}
