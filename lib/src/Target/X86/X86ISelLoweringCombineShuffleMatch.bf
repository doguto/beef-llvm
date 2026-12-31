// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (instructions for shuffle masks)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	static SDValue NarrowLoadToVZLoad(LoadSDNode ln, MVT memVT, MVT type, SelectionDAG dag)
	{
		// Can't if the load is volatile or atomic.
		if (!ln.IsSimple)
			return default;
		let tys = dag.GetVTList(type, MVT.Other);
		SDValue[?] ops = .(ln.Chain, ln.BasePtr);
		return dag.GetMemIntrinsicNode(X86ISD.VZEXT_LOAD, ln, tys, ops, memVT, ln.PointerInfo, ln.BaseAlign, ln.mMMO.mFlags);
	}

	/// Attempt to match a combined shuffle mask against supported unary shuffle
	/// instructions.
	/// TODO: Investigate sharing more of this with shuffle lowering.
	static bool MatchUnaryShuffle(MVT maskVT, Span<int32> mask, bool allowFloatDomain, bool allowIntDomain, SDValue v1, SelectionDAG dag,
		X86Subtarget subtarget, ref int32 shuffle, ref MVT srcVT, ref MVT dstVT)
	{
		let numMaskElts = mask.Count;
		int maskEltSize = maskVT.ScalarBits;
		// Match against a VZEXT_MOVL vXi32 and vXi16 zero-extending instruction.
		if ((mask[0] == 0) && ((maskEltSize == 32) || ((maskEltSize == 16) && subtarget.HasFP16)))
		{
			if ((IsUndefOrZero(mask[1]) && IsUndefInRange(mask, 2, numMaskElts - 2)) || ((v1.Opcode == ISD.SCALAR_TO_VECTOR) &&
				IsUndefOrZeroInRange(mask, 1, numMaskElts - 1)))
			{
				shuffle = X86ISD.VZEXT_MOVL;
				if (maskEltSize == 16)
					srcVT = dstVT = MVT.Vector(MVT.f16, maskVT.Count);
				else
					srcVT = dstVT = !subtarget.HasSSE2 ? MVT.v4f32 : maskVT;
				return true;
			}
		}
		// Match against a ANY/SIGN/ZERO_EXTEND_VECTOR_INREG instruction.
		if (allowIntDomain && ((maskVT.Is128BitVector && subtarget.HasSSE41) || (maskVT.Is256BitVector && subtarget.HasInt256) || (maskVT.Is512BitVector &&
			subtarget.UseAVX512Regs)))
		{
			int maxScale = 64 / maskEltSize;
			let useSign = (v1.ScalarBits == maskEltSize) && (dag.ComputeNumSignBits(v1) == maskEltSize);
			for (int scale = 2; scale <= maxScale; scale *= 2)
			{
				// Skip 512-bit VPMOV?XBW on non-AVX512BW targets.
				if ((scale == 2) && (maskVT == MVT.v64i8) && !subtarget.UseBWIRegs)
					continue;
				var matchAny = true;
				var matchZero = true;
				var matchSign = useSign;
				int numDstElts = numMaskElts / scale;
				for (int i = 0; (i != numDstElts) && (matchAny || matchSign || matchZero); ++i)
				{
					if (!IsUndefOrEqual(mask[i * scale], i))
					{
						matchAny = matchSign = matchZero = false;
						break;
					}
					int pos = (i * scale) + 1;
					int len = scale - 1;
					matchAny &= IsUndefInRange(mask, pos, len);
					matchZero &= IsUndefOrZeroInRange(mask, pos, len);
					matchSign &= IsUndefOrEqualInRange(mask, i, pos, len);
				}
				if (matchAny || matchSign || matchZero)
				{
					let srcSize = Math.Max(128, numDstElts * maskEltSize);
					let scalarTy = maskVT.IsInteger ? maskVT.Scalar : MVT.Integer(maskEltSize);
					srcVT = MVT.Vector(scalarTy, srcSize / maskEltSize);
					shuffle = matchAny ? ISD.ANY_EXTEND : (matchSign ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND);
					if (srcVT.Count != numDstElts)
						shuffle = SelectionDAG.GetOpcodeExtendVectorInReg(shuffle);
					dstVT = MVT.Integer(scale * maskEltSize);
					dstVT = MVT.Vector(dstVT, numDstElts);
					return true;
				}
			}
		}
		// Match against a VZEXT_MOVL instruction, SSE1 only supports 32-bits (MOVSS).
		if (((maskEltSize == 32) || ((maskEltSize == 64) && subtarget.HasSSE2) || ((maskEltSize == 16) && subtarget.HasFP16)) && IsUndefOrEqual(mask[0], 0) &&
			IsUndefOrZeroInRange(mask, 1, numMaskElts - 1))
		{
			shuffle = X86ISD.VZEXT_MOVL;
			if (maskEltSize == 16)
				srcVT = dstVT = MVT.Vector(MVT.f16, maskVT.Count);
			else
				srcVT = dstVT = !subtarget.HasSSE2 ? MVT.v4f32 : maskVT;
			return true;
		}
		// Check if we have SSE3 which will let us use MOVDDUP etc. The
		// instructions are no slower than UNPCKLPD but has the option to
		// fold the input operand into even an unaligned memory load.
		if (maskVT.Is128BitVector && subtarget.HasSSE3 && allowFloatDomain)
		{
			if (IsTargetShuffleEquivalent(maskVT, mask, int32[?](0, 0), dag, v1))
			{
				shuffle = X86ISD.MOVDDUP;
				srcVT = dstVT = MVT.v2f64;
				return true;
			}
			if (IsTargetShuffleEquivalent(maskVT, mask, int32[?](0, 0, 2, 2), dag, v1))
			{
				shuffle = X86ISD.MOVSLDUP;
				srcVT = dstVT = MVT.v4f32;
				return true;
			}
			if (IsTargetShuffleEquivalent(maskVT, mask, int32[?](1, 1, 3, 3), dag, v1))
			{
				shuffle = X86ISD.MOVSHDUP;
				srcVT = dstVT = MVT.v4f32;
				return true;
			}
		}
		if (maskVT.Is256BitVector && allowFloatDomain)
		{
			if (IsTargetShuffleEquivalent(maskVT, mask, int32[?](0, 0, 2, 2), dag, v1))
			{
				shuffle = X86ISD.MOVDDUP;
				srcVT = dstVT = MVT.v4f64;
				return true;
			}
			if (IsTargetShuffleEquivalent(maskVT, mask, int32[?](0, 0, 2, 2, 4, 4, 6, 6), dag, v1))
			{
				shuffle = X86ISD.MOVSLDUP;
				srcVT = dstVT = MVT.v8f32;
				return true;
			}
			if (IsTargetShuffleEquivalent(maskVT, mask, int32[?](1, 1, 3, 3, 5, 5, 7, 7), dag, v1))
			{
				shuffle = X86ISD.MOVSHDUP;
				srcVT = dstVT = MVT.v8f32;
				return true;
			}
		}
		if (maskVT.Is512BitVector && allowFloatDomain)
		{
			if (IsTargetShuffleEquivalent(maskVT, mask, int32[?](0, 0, 2, 2, 4, 4, 6, 6), dag, v1))
			{
				shuffle = X86ISD.MOVDDUP;
				srcVT = dstVT = MVT.v8f64;
				return true;
			}
			if (IsTargetShuffleEquivalent(maskVT, mask, int32[?](0, 0, 2, 2, 4, 4, 6, 6, 8, 8, 10, 10, 12, 12, 14, 14), dag, v1))
			{
				shuffle = X86ISD.MOVSLDUP;
				srcVT = dstVT = MVT.v16f32;
				return true;
			}
			if (IsTargetShuffleEquivalent(maskVT, mask, int32[?](1, 1, 3, 3, 5, 5, 7, 7, 9, 9, 11, 11, 13, 13, 15, 15), dag, v1))
			{
				shuffle = X86ISD.MOVSHDUP;
				srcVT = dstVT = MVT.v16f32;
				return true;
			}
		}
		return false;
	}

	/// Attempt to match a combined shuffle mask against supported unary immediate
	/// permute instructions.
	/// TODO: Investigate sharing more of this with shuffle lowering.
	static bool MatchUnaryPermuteShuffle(MVT maskVT, Span<int32> mask, APInt zeroable, bool allowFloatDomain, bool allowIntDomain, SelectionDAG dag,
		X86Subtarget subtarget, ref int32 shuffle, ref MVT shuffleVT, ref int permuteImm)
	{
		let numMaskElts = mask.Count;
		int inputSizeInBits = maskVT.Bits;
		int maskScalarSizeInBits = inputSizeInBits / numMaskElts;
		let maskEltVT = MVT.Integer(maskScalarSizeInBits);
		let containsZeros = IsAnyZero(mask);
		// Handle VPERMI/VPERMILPD vXi64/vXi64 patterns.
		if (!containsZeros && (maskScalarSizeInBits == 64))
		{
			// Check for lane crossing permutes.
			if (Is128BitLaneCrossingShuffleMask(maskEltVT, mask))
			{
				// PERMPD/PERMQ permutes within a 256-bit vector (AVX2+).
				if (subtarget.HasAVX2 && maskVT.Is256BitVector)
				{
					shuffle = X86ISD.VPERMI;
					shuffleVT = allowFloatDomain ? MVT.v4f64 : MVT.v4i64;
					permuteImm = GetV4X86ShuffleImm(mask);
					return true;
				}
				if (subtarget.HasAVX512 && maskVT.Is512BitVector)
				{
					let repeatedMask = scope List<int32>();
					if (Is256BitLaneRepeatedShuffleMask(MVT.v8f64, mask, repeatedMask))
					{
						shuffle = X86ISD.VPERMI;
						shuffleVT = allowFloatDomain ? MVT.v8f64 : MVT.v8i64;
						permuteImm = GetV4X86ShuffleImm(repeatedMask);
						return true;
					}
				}
			}
			else if (allowFloatDomain && subtarget.HasAVX)
			{
				// VPERMILPD can permute with a non-repeating shuffle.
				shuffle = X86ISD.VPERMILPI;
				shuffleVT = MVT.Vector(MVT.f64, mask.Count);
				permuteImm = 0;
				let e = mask.Count;
				for (int i = 0; i != e; ++i)
				{
					let m = mask[i];
					if (m == cSentinelUndef)
						continue;
					permuteImm |= (m & 1) << i;
				}
				return true;
			}
		}
		// We are checking for shuffle match or shift match. Loop twice so we can
		// order which we try and match first depending on target preference.
		for (int order = 0; order < 2; ++order)
		{
			if (subtarget.PreferLowerShuffleAsShift ? (order == 1) : (order == 0))
			{
				// Handle PSHUFD/VPERMILPI vXi32/vXf32 repeated patterns.
				// AVX introduced the VPERMILPD/VPERMILPS float permutes, before then we
				// had to use 2-input SHUFPD/SHUFPS shuffles (not handled here).
				if (((maskScalarSizeInBits == 64) || (maskScalarSizeInBits == 32)) && !containsZeros && (allowIntDomain || subtarget.HasAVX))
				{
					let repeatedMask = scope List<int32>();
					if (Is128BitLaneRepeatedShuffleMask(maskEltVT, mask, repeatedMask))
					{
						// Narrow the repeated mask to create 32-bit element permutes.
						let wordMask = scope List<int32>(repeatedMask);
						if (maskScalarSizeInBits == 64)
							VectorUtils.NarrowShuffleMaskElts(2, repeatedMask, wordMask);
						shuffle = allowIntDomain ? X86ISD.PSHUFD : X86ISD.VPERMILPI;
						shuffleVT = allowIntDomain ? MVT.i32 : MVT.f32;
						shuffleVT = MVT.Vector(shuffleVT, inputSizeInBits / 32);
						permuteImm = GetV4X86ShuffleImm(wordMask);
						return true;
					}
				}
				// Handle PSHUFLW/PSHUFHW vXi16 repeated patterns.
				if (!containsZeros && allowIntDomain && (maskScalarSizeInBits == 16) && ((maskVT.Is128BitVector && subtarget.HasSSE2) || (maskVT.Is256BitVector &&
					subtarget.HasAVX2) || (maskVT.Is512BitVector && subtarget.HasBWI)))
				{
					let repeatedMask = scope List<int32>();
					if (Is128BitLaneRepeatedShuffleMask(maskEltVT, mask, repeatedMask))
					{
						let loMask = Span<int32>(repeatedMask.Ptr + 0, 4);
						let hiMask = Span<int32>(repeatedMask.Ptr + 4, 4);
						// PSHUFLW: permute lower 4 elements only.
						if (IsUndefOrInRange(loMask, 0, 4) && IsSequentialOrUndefInRange(hiMask, 0, 4, 4))
						{
							shuffle = X86ISD.PSHUFLW;
							shuffleVT = MVT.Vector(MVT.i16, inputSizeInBits / 16);
							permuteImm = GetV4X86ShuffleImm(loMask);
							return true;
						}
						// PSHUFHW: permute upper 4 elements only.
						if (IsUndefOrInRange(hiMask, 4, 8) && IsSequentialOrUndefInRange(loMask, 0, 4, 0))
						{
							// Offset the HiMask so that we can create the shuffle immediate.
							int32[4] offsetHiMask = ?;
							for (int i = 0; i != 4; ++i)
								offsetHiMask[i] = (hiMask[i] < 0) ? hiMask[i] : (hiMask[i] - 4);
							shuffle = X86ISD.PSHUFHW;
							shuffleVT = MVT.Vector(MVT.i16, inputSizeInBits / 16);
							permuteImm = GetV4X86ShuffleImm(offsetHiMask);
							return true;
						}
					}
				}
			}
			else
			{
				// Attempt to match against bit rotates.
				if (!containsZeros && allowIntDomain && (maskScalarSizeInBits < 64) && ((maskVT.Is128BitVector && subtarget.HasXOP) || subtarget.HasAVX512))
				{
					let rotateAmt = MatchShuffleAsBitRotate(ref shuffleVT, maskScalarSizeInBits, subtarget, mask);
					if (0 < rotateAmt)
					{
						shuffle = X86ISD.VROTLI;
						permuteImm = rotateAmt;
						return true;
					}
				}
			}
			// Attempt to match against byte/bit shifts.
			if (allowIntDomain && ((maskVT.Is128BitVector && subtarget.HasSSE2) || (maskVT.Is256BitVector && subtarget.HasAVX2) || (maskVT.Is512BitVector &&
				subtarget.HasAVX512)))
			{
				let shiftAmt = MatchShuffleAsShift(ref shuffleVT, ref shuffle, maskScalarSizeInBits, mask, 0, zeroable, subtarget);
				if ((0 < shiftAmt) && (!shuffleVT.Is512BitVector || subtarget.HasBWI || (32 <= shuffleVT.ScalarBits)))
				{
					// Byte shifts can be slower so only match them on second attempt.
					if ((order == 0) && ((shuffle == X86ISD.VSHLDQ) || (shuffle == X86ISD.VSRLDQ)))
						continue;
					permuteImm = shiftAmt;
					return true;
				}
			}
		}
		return false;
	}

	/// Attempt to match a combined unary shuffle mask against supported binary
	/// shuffle instructions.
	/// TODO: Investigate sharing more of this with shuffle lowering.
	static bool MatchBinaryShuffle(MVT maskVT, Span<int32> mask, bool allowFloatDomain, bool allowIntDomain, ref SDValue v1, ref SDValue v2, SDLoc loc,
		SelectionDAG dag, X86Subtarget subtarget, ref int32 shuffle, ref MVT srcVT, ref MVT dstVT, bool isUnary)
	{
		let numMaskElts = mask.Count;
		int eltSizeInBits = maskVT.ScalarBits;
		int sizeInBits = maskVT.Bits;
		if (maskVT.Is128BitVector)
		{
			if (IsTargetShuffleEquivalent(maskVT, mask, int32[?](0, 0), dag) && allowFloatDomain)
			{
				v2 = v1;
				v1 = (cSentinelUndef == mask[0]) ? dag.GetUndef(MVT.v4f32) : v1;
				shuffle = subtarget.HasSSE2 ? X86ISD.UNPCKL : X86ISD.MOVLHPS;
				srcVT = dstVT = subtarget.HasSSE2 ? MVT.v2f64 : MVT.v4f32;
				return true;
			}
			if (IsTargetShuffleEquivalent(maskVT, mask, int32[?](1, 1), dag) && allowFloatDomain)
			{
				v2 = v1;
				shuffle = subtarget.HasSSE2 ? X86ISD.UNPCKH : X86ISD.MOVHLPS;
				srcVT = dstVT = subtarget.HasSSE2 ? MVT.v2f64 : MVT.v4f32;
				return true;
			}
			if (IsTargetShuffleEquivalent(maskVT, mask, int32[?](0, 3), dag) && subtarget.HasSSE2 && (allowFloatDomain || !subtarget.HasSSE41))
			{
				Swap!(ref v1, ref v2);
				shuffle = X86ISD.MOVSD;
				srcVT = dstVT = MVT.v2f64;
				return true;
			}
			if (IsTargetShuffleEquivalent(maskVT, mask, int32[?](4, 1, 2, 3), dag) && (allowFloatDomain || !subtarget.HasSSE41))
			{
				shuffle = X86ISD.MOVSS;
				srcVT = dstVT = MVT.v4f32;
				return true;
			}
			if (IsTargetShuffleEquivalent(maskVT, mask, int32[?](8, 1, 2, 3, 4, 5, 6, 7), dag) && subtarget.HasFP16)
			{
				shuffle = X86ISD.MOVSH;
				srcVT = dstVT = MVT.v8f16;
				return true;
			}
		}
		// Attempt to match against either an unary or binary PACKSS/PACKUS shuffle.
		if ((((maskVT == MVT.v8i16) || (maskVT == MVT.v16i8)) && subtarget.HasSSE2) || (((maskVT == MVT.v16i16) || (maskVT == MVT.v32i8)) &&
			subtarget.HasInt256) || (((maskVT == MVT.v32i16) || (maskVT == MVT.v64i8)) && subtarget.HasBWI))
		{
			if (MatchShuffleWithPACK(maskVT, ref srcVT, ref v1, ref v2, ref shuffle, mask, dag, subtarget))
			{
				dstVT = maskVT;
				return true;
			}
		}
		// TODO: Can we handle this inside matchShuffleWithPACK?
		if ((maskVT == MVT.v4i32) && subtarget.HasSSE2 && IsTargetShuffleEquivalent(maskVT, mask, int32[?](0, 2, 4, 6), dag) && (v1.ScalarBits == 64) &&
			(v2.ScalarBits == 64))
		{
			// Use (SSE41) PACKUSWD if the leading zerobits goto the lowest 16-bits.
			let minLZV1 = dag.ComputeKnownBits(v1).CountMinLeadingZeros;
			let minLZV2 = dag.ComputeKnownBits(v2).CountMinLeadingZeros;
			if (subtarget.HasSSE41 && (minLZV1 >= 48) && (minLZV2 >= 48))
			{
				srcVT = MVT.v4i32;
				dstVT = MVT.v8i16;
				shuffle = X86ISD.PACKUS;
				return true;
			}
			// Use PACKUSBW if the leading zerobits goto the lowest 8-bits.
			if ((minLZV1 >= 56) && (minLZV2 >= 56))
			{
				srcVT = MVT.v8i16;
				dstVT = MVT.v16i8;
				shuffle = X86ISD.PACKUS;
				return true;
			}
			// Use PACKSSWD if the signbits extend to the lowest 16-bits.
			if ((dag.ComputeNumSignBits(v1) > 48) && (dag.ComputeNumSignBits(v2) > 48))
			{
				srcVT = MVT.v4i32;
				dstVT = MVT.v8i16;
				shuffle = X86ISD.PACKSS;
				return true;
			}
		}
		// Attempt to match against either a unary or binary UNPCKL/UNPCKH shuffle.
		if (((maskVT == MVT.v4f32) && subtarget.HasSSE1) || (maskVT.Is128BitVector && subtarget.HasSSE2) || (maskVT.Is256BitVector && (32 <= eltSizeInBits) &&
			subtarget.HasAVX) || (maskVT.Is256BitVector && subtarget.HasAVX2) || (maskVT.Is512BitVector && subtarget.HasAVX512 &&
			((32 <= eltSizeInBits) || subtarget.HasBWI)))
		{
			if (MatchShuffleWithUNPCK(maskVT, ref v1, ref v2, ref shuffle, isUnary, mask, loc, dag, subtarget))
			{
				srcVT = dstVT = maskVT;
				if (maskVT.Is256BitVector && !subtarget.HasAVX2)
					srcVT = dstVT = (32 == eltSizeInBits) ? MVT.v8f32 : MVT.v4f64;
				return true;
			}
		}
		// Attempt to match against a OR if we're performing a blend shuffle and the
		// non-blended source element is zero in each case.
		// TODO: Handle cases where V1/V2 sizes doesn't match SizeInBits.
		if ((sizeInBits == v1.Bits) && (sizeInBits == v2.Bits) && ((eltSizeInBits % v1.ScalarBits) == 0) && ((eltSizeInBits % v2.ScalarBits) == 0))
		{
			var isBlend = true;
			let numV1Elts = v1.Type.Count;
			let numV2Elts = v2.Type.Count;
			int scale1 = numV1Elts / numMaskElts;
			int scale2 = numV2Elts / numMaskElts;
			var demandedZeroV1 = APInt.Zero(numV1Elts);
			var demandedZeroV2 = APInt.Zero(numV2Elts);
			for (int i = 0; i != numMaskElts; ++i)
			{
				let m = mask[i];
				if (m == cSentinelUndef)
					continue;
				if (m == cSentinelZero)
				{
					demandedZeroV1.SetBits(i * scale1, (i + 1) * scale1);
					demandedZeroV2.SetBits(i * scale2, (i + 1) * scale2);
					continue;
				}
				if (m == i)
				{
					demandedZeroV2.SetBits(i * scale2, (i + 1) * scale2);
					continue;
				}
				if (m == (i + numMaskElts))
				{
					demandedZeroV1.SetBits(i * scale1, (i + 1) * scale1);
					continue;
				}
				isBlend = false;
				break;
			}
			if (isBlend)
			{
				if (dag.MaskedVectorIsZero(v1, demandedZeroV1) && dag.MaskedVectorIsZero(v2, demandedZeroV2))
				{
					shuffle = ISD.OR;
					srcVT = dstVT = maskVT.ChangeTypeToInteger();
					return true;
				}
				if ((numV1Elts == numV2Elts) && (numV1Elts == numMaskElts))
				{
					// FIXME: handle mismatched sizes?
					// TODO: investigate if `ISD::OR` handling in
					// `TargetLowering::SimplifyDemandedVectorElts` can be improved instead.
					KnownBits ComputeKnownBitsElementWise(SDValue v)
					{
						let numElts = v.Type.Count;
						var known = KnownBits(numElts);
						for (int eltIdx = 0; eltIdx != numElts; ++eltIdx)
						{
							let mask = APInt.OneBit(numElts, eltIdx);
							let peepholeKnown = dag.ComputeKnownBits(v, mask);
							if (peepholeKnown.IsZero)
								known.mZero.SetBit(eltIdx);
							if (peepholeKnown.IsAllOnes)
								known.mOne.SetBit(eltIdx);
						}
						return known;
					}
					let v1Known = ComputeKnownBitsElementWise(v1);
					let v2Known = ComputeKnownBitsElementWise(v2);
					for (int i = 0; (i != numMaskElts) && isBlend; ++i)
					{
						let m = mask[i];
						if (m == cSentinelUndef)
							continue;
						if (m == cSentinelZero)
						{
							isBlend &= v1Known.mZero[i] && v2Known.mZero[i];
							continue;
						}
						if (m == i)
						{
							isBlend &= v2Known.mZero[i] || v1Known.mOne[i];
							continue;
						}
						if (m == (i + numMaskElts))
						{
							isBlend &= v1Known.mZero[i] || v2Known.mOne[i];
							continue;
						}
						Runtime.FatalError("will not get here.");
					}
					if (isBlend)
					{
						shuffle = ISD.OR;
						srcVT = dstVT = maskVT.ChangeTypeToInteger();
						return true;
					}
				}
			}
		}
		return false;
	}

	static bool MatchBinaryPermuteShuffle(MVT maskVT, Span<int32> mask, APInt zeroable, bool allowFloatDomain, bool allowIntDomain, ref SDValue v1,
		ref SDValue v2, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget, ref int32 shuffle, ref MVT shuffleVT, ref int permuteImm)
	{
		let numMaskElts = mask.Count;
		int eltSizeInBits = maskVT.ScalarBits;
		// Attempt to match against VALIGND/VALIGNQ rotate.
		if (allowIntDomain && ((eltSizeInBits == 64) || (eltSizeInBits == 32)) && ((maskVT.Is128BitVector && subtarget.HasVLX) || (maskVT.Is256BitVector &&
			subtarget.HasVLX) || (maskVT.Is512BitVector && subtarget.HasAVX512)))
		{
			let alignVT = MVT.Vector(MVT.Integer(eltSizeInBits), maskVT.Bits / eltSizeInBits);
			if (!IsAnyZero(mask))
			{
				let rotation = MatchShuffleAsElementRotate(ref v1, ref v2, mask);
				if (0 < rotation)
				{
					shuffle = X86ISD.VALIGN;
					shuffleVT = alignVT;
					permuteImm = rotation;
					return true;
				}
			}
			// See if we can use VALIGN as a cross-lane version of VSHLDQ/VSRLDQ.
			let zeroLo = zeroable.CountTrailingOnes();
			let zeroHi = zeroable.CountLeadingOnes();
			if (zeroLo != 0)
			{
				let shiftMask = scope List<int32>()..Resize(numMaskElts, cSentinelZero);
				Iota(shiftMask, zeroLo, shiftMask.Count, 0);
				if (IsTargetShuffleEquivalent(maskVT, mask, shiftMask, dag, v1))
				{
					v2 = GetZeroVector(alignVT, subtarget, dag, loc);
					shuffle = X86ISD.VALIGN;
					shuffleVT = alignVT;
					permuteImm = numMaskElts - zeroLo;
					return true;
				}
			}
			if (zeroHi != 0)
			{
				let shiftMask = scope List<int32>()..Resize(numMaskElts, cSentinelZero);
				Iota(shiftMask, 0, numMaskElts - zeroHi, zeroHi);
				if (IsTargetShuffleEquivalent(maskVT, mask, shiftMask, dag, v1))
				{
					v2 = v1;
					v1 = GetZeroVector(alignVT, subtarget, dag, loc);
					shuffle = X86ISD.VALIGN;
					shuffleVT = alignVT;
					permuteImm = zeroHi;
					return true;
				}
			}
		}
		// Attempt to match against PALIGNR byte rotate.
		if (allowIntDomain && ((maskVT.Is128BitVector && subtarget.HasSSSE3) || (maskVT.Is256BitVector && subtarget.HasAVX2) || (maskVT.Is512BitVector &&
			subtarget.HasBWI)))
		{
			let byteRotation = MatchShuffleAsByteRotate(maskVT, ref v1, ref v2, mask);
			if (0 < byteRotation)
			{
				shuffle = X86ISD.PALIGNR;
				shuffleVT = MVT.Vector(MVT.i8, maskVT.Bits / 8);
				permuteImm = byteRotation;
				return true;
			}
		}
		// Attempt to combine to X86ISD::BLENDI.
		if (((numMaskElts <= 8) && ((subtarget.HasSSE41 && maskVT.Is128BitVector) || (subtarget.HasAVX &&
			maskVT.Is256BitVector))) || ((maskVT == MVT.v16i16) && subtarget.HasAVX2))
		{
			uint64 blendMask = 0;
			var forceV1Zero = false;
			var forceV2Zero = false;
			let targetMask = scope List<int32>(mask);
			if (MatchShuffleAsBlend(maskVT, v1, v2, targetMask, zeroable, ref forceV1Zero, ref forceV2Zero, ref blendMask))
			{
				if (maskVT == MVT.v16i16)
				{
					// We can only use v16i16 PBLENDW if the lanes are repeated.
					let repeatedMask = scope List<int32>();
					if (IsRepeatedTargetShuffleMask(128, maskVT, targetMask, repeatedMask))
					{
						permuteImm = 0;
						for (int i = 0; i < 8; ++i)
						{
							if (repeatedMask[i] >= 8)
								permuteImm |= 1 << i;
						}
						v1 = forceV1Zero ? GetZeroVector(maskVT, subtarget, dag, loc) : v1;
						v2 = forceV2Zero ? GetZeroVector(maskVT, subtarget, dag, loc) : v2;
						shuffle = X86ISD.BLENDI;
						shuffleVT = maskVT;
						return true;
					}
				}
				else
				{
					v1 = forceV1Zero ? GetZeroVector(maskVT, subtarget, dag, loc) : v1;
					v2 = forceV2Zero ? GetZeroVector(maskVT, subtarget, dag, loc) : v2;
					permuteImm = (int)blendMask;
					shuffle = X86ISD.BLENDI;
					shuffleVT = maskVT;
					return true;
				}
			}
		}
		// Attempt to combine to INSERTPS, but only if it has elements that need to
		// be set to zero.
		if (allowFloatDomain && (eltSizeInBits == 32) && subtarget.HasSSE41 && maskVT.Is128BitVector && IsAnyZero(mask) &&
			MatchShuffleAsInsertPS(ref v1, ref v2, ref permuteImm, zeroable, mask, dag))
		{
			shuffle = X86ISD.INSERTPS;
			shuffleVT = MVT.v4f32;
			return true;
		}
		// Attempt to combine to SHUFPD.
		if (allowFloatDomain && (eltSizeInBits == 64) && ((maskVT.Is128BitVector && subtarget.HasSSE2) || (maskVT.Is256BitVector &&
			subtarget.HasAVX) || (maskVT.Is512BitVector && subtarget.HasAVX512)))
		{
			var forceV1Zero = false;
			var forceV2Zero = false;
			if (MatchShuffleWithSHUFPD(maskVT, ref v1, ref v2, ref forceV1Zero, ref forceV2Zero, ref permuteImm, mask, zeroable))
			{
				v1 = forceV1Zero ? GetZeroVector(maskVT, subtarget, dag, loc) : v1;
				v2 = forceV2Zero ? GetZeroVector(maskVT, subtarget, dag, loc) : v2;
				shuffle = X86ISD.SHUFP;
				shuffleVT = MVT.Vector(MVT.f64, maskVT.Bits / 64);
				return true;
			}
		}
		// Attempt to combine to SHUFPS.
		if (allowFloatDomain && (eltSizeInBits == 32) && ((maskVT.Is128BitVector && subtarget.HasSSE1) || (maskVT.Is256BitVector &&
			subtarget.HasAVX) || (maskVT.Is512BitVector && subtarget.HasAVX512)))
		{
			let repeatedMask = scope List<int32>();
			if (IsRepeatedTargetShuffleMask(128, maskVT, mask, repeatedMask))
			{
				// Match each half of the repeated mask, to determine if its just
				// referencing one of the vectors, is zeroable or entirely undef.
				SDValue MatchHalf(int offset, ref int32 s0, ref int32 s1)
				{
					let m0 = repeatedMask[offset];
					let m1 = repeatedMask[offset + 1];
					if (IsUndefInRange(repeatedMask, offset, 2))
						return dag.GetUndef(maskVT);
					else if (IsUndefOrZeroInRange(repeatedMask, offset, 2))
					{
						s0 = (cSentinelUndef == m0) ? -1 : 0;
						s1 = (cSentinelUndef == m1) ? -1 : 1;
						return GetZeroVector(maskVT, subtarget, dag, loc);
					}
					else if (IsUndefOrInRange(m0, 0, 4) && IsUndefOrInRange(m1, 0, 4))
					{
						s0 = (cSentinelUndef == m0) ? -1 : (m0 & 3);
						s1 = (cSentinelUndef == m1) ? -1 : (m1 & 3);
						return v1;
					}
					else if (IsUndefOrInRange(m0, 4, 8) && IsUndefOrInRange(m1, 4, 8))
					{
						s0 = (cSentinelUndef == m0) ? -1 : (m0 & 3);
						s1 = (cSentinelUndef == m1) ? -1 : (m1 & 3);
						return v2;
					}
					return default;
				}
				int32[?] shufMask = .(-1, -1, -1, -1);
				let lo = MatchHalf(0, ref shufMask[0], ref shufMask[1]);
				let hi = MatchHalf(2, ref shufMask[2], ref shufMask[3]);
				if (lo.IsValid && hi.IsValid)
				{
					v1 = lo;
					v2 = hi;
					shuffle = X86ISD.SHUFP;
					shuffleVT = MVT.Vector(MVT.f32, maskVT.Bits / 32);
					permuteImm = GetV4X86ShuffleImm(shufMask);
					return true;
				}
			}
		}
		// Attempt to combine to INSERTPS more generally if X86ISD::SHUFP failed.
		if (allowFloatDomain && (eltSizeInBits == 32) && subtarget.HasSSE41 && maskVT.Is128BitVector &&
			MatchShuffleAsInsertPS(ref v1, ref v2, ref permuteImm, zeroable, mask, dag))
		{
			shuffle = X86ISD.INSERTPS;
			shuffleVT = MVT.v4f32;
			return true;
		}
		return false;
	}

	/// Combine an arbitrary chain of shuffles into a single instruction if
	/// possible.
	/// This is the leaf of the recursive combine below. When we have found some
	/// chain of single-use x86 shuffle instructions and accumulated the combined
	/// shuffle mask represented by them, this will try to pattern match that mask
	/// into either a single instruction if there is a special purpose instruction
	/// for this operation, or into a PSHUFB instruction which is a fully general
	/// instruction but should only be used to replace chains over a certain depth.
	static SDValue CombineX86ShuffleChain(Span<SDValue> inputs, int32 rootOpc, MVT rootVT, Span<int32> baseMask, int depth, Span<SDNode> srcNodes,
		bool allowVariableCrossLaneMask, bool allowVariablePerLaneMask, bool isMaskedShuffle, SelectionDAG dag, SDLoc loc, X86Subtarget subtarget)
	{
		var srcNodes;
		var allowVariableCrossLaneMask;
		var allowVariablePerLaneMask;
		int rootSizeInBits = rootVT.Bits;
		let numRootElts = rootVT.Count;
		// Canonicalize shuffle input op to the requested type.
		SDValue CanonicalizeShuffleInput(MVT type, SDValue op)
		{
			var op;
			if (type.Bits > op.Bits)
				op = WidenSubVector(op, false, subtarget, dag, loc, type.Bits);
			else if (type.Bits < op.Bits)
				op = ExtractSubVector(op, 0, dag, loc, type.Bits);
			return dag.GetBitcast(type, op);
		}
		// Find the inputs that enter the chain. Note that multiple uses are OK
		// here, we're not going to remove the operands we find.
		let unaryShuffle = inputs.Count == 1;
		var v1 = SDPattern.PeekThroughBitcasts(inputs[0]);
		var v2 = unaryShuffle ? dag.GetUndef(v1.Type) : SDPattern.PeekThroughBitcasts(inputs[1]);
		let vt1 = v1.SimpleType;
		let vt2 = v2.SimpleType;
		SDValue res = default;
		let numBaseMaskElts = baseMask.Count;
		if (numBaseMaskElts == 1)
			return CanonicalizeShuffleInput(rootVT, v1);
		let optForSize = dag.ShouldOptForSize;
		int baseMaskEltSizeInBits = rootSizeInBits / numBaseMaskElts;
		var floatDomain = vt1.IsFloatingPoint || vt2.IsFloatingPoint || (rootVT.IsFloatingPoint && (depth >= 1)) || (rootVT.Is256BitVector &&
			!subtarget.HasAVX2);
		// If we are shuffling a splat (and not introducing zeros) then we can just
		// use it directly. This works for smaller elements as well as they already
		// repeat across each mask element.
		if (unaryShuffle && !IsAnyZero(baseMask) && (v1.Bits >= rootSizeInBits) && ((baseMaskEltSizeInBits % v1.ScalarBits) == 0) &&
			dag.IsSplatValue(v1, false))
			return CanonicalizeShuffleInput(rootVT, v1);
		let mask = scope List<int32>(baseMask);
		// See if the shuffle is a hidden identity shuffle - repeated args in HOPs
		// etc. can be simplified.
		if ((vt1 == vt2) && (vt1.Bits == rootSizeInBits) && vt1.IsVector)
		{
			let scaledMask = scope List<int32>();
			let identityMask = scope List<int32>();
			let numElts = vt1.Count;
			if ((mask.Count <= numElts) && ScaleShuffleElements(mask, numElts, scaledMask))
			{
				for (int i = 0; i != numElts; ++i)
					identityMask.Add((int32)(i));
				if (IsTargetShuffleEquivalent(rootVT, scaledMask, identityMask, dag, v1, v2))
					return CanonicalizeShuffleInput(rootVT, v1);
			}
		}
		// Handle 128/256-bit lane shuffles of 512-bit vectors.
		if (rootVT.Is512BitVector && ((numBaseMaskElts == 2) || (numBaseMaskElts == 4)))
		{
			// If the upper subvectors are zeroable, then an extract+insert is more
			// optimal than using X86ISD::SHUF128. The insertion is free, even if it has
			// to zero the upper subvectors.
			if (IsUndefOrZeroInRange(mask, 1, numBaseMaskElts - 1))
			{
				if ((depth == 0) && (rootOpc == ISD.INSERT_SUBVECTOR))
					return default;
				// Nothing to do!
				res = CanonicalizeShuffleInput(rootVT, v1);
				int subIdx = mask[0] * (numRootElts / numBaseMaskElts);
				let useZero = IsAnyZero(mask);
				res = ExtractSubVector(res, subIdx, dag, loc, baseMaskEltSizeInBits);
				return WidenSubVector(res, useZero, subtarget, dag, loc, rootSizeInBits);
			}
			// Narrow shuffle mask to v4x128.
			let scaledMask = scope List<int32>();
			VectorUtils.NarrowShuffleMaskElts(baseMaskEltSizeInBits / 128, mask, scaledMask);
			// Try to lower to vshuf64x2/vshuf32x4.
			SDValue MatchSHUF128(MVT shuffleVT, SDLoc loc, Span<int32> scaledMask, SDValue v1, SDValue v2, SelectionDAG dag)
			{
				int32[?] permMask = .(-1, -1, -1, -1);
				// Ensure elements came from the same Op.
				SDValue[?] ops = .(dag.GetUndef(shuffleVT), dag.GetUndef(shuffleVT));
				for (int i = 0; i < 4; ++i)
				{
					if (scaledMask[i] < 0)
						continue;
					let op = (scaledMask[i] >= 4) ? v2 : v1;
					int opIndex = i / 2;
					if (ops[opIndex].IsUndef)
						ops[opIndex] = op;
					else if (ops[opIndex] != op)
						return default;
					permMask[i] = scaledMask[i] % 4;
				}
				return dag.GetNode(X86ISD.SHUF128, loc, shuffleVT, CanonicalizeShuffleInput(shuffleVT, ops[0]), CanonicalizeShuffleInput(shuffleVT, ops[1]),
					GetV4X86ShuffleImm8ForMask(permMask, loc, dag));
			}
			// FIXME: Is there a better way to do this? is256BitLaneRepeatedShuffleMask
			// doesn't work because our mask is for 128 bits and we don't have an MVT
			// to match that.
			let preferPERMQ = unaryShuffle && !IsFreeToSplitVector(v1, dag) && IsUndefOrInRange(scaledMask[0], 0, 2) && IsUndefOrInRange(scaledMask[1], 0, 2) &&
				IsUndefOrInRange(scaledMask[2], 2, 4) && IsUndefOrInRange(scaledMask[3], 2, 4) &&
				((scaledMask[0] < 0) || (scaledMask[2] < 0) || (scaledMask[0] == (scaledMask[2] % 2))) &&
				((scaledMask[1] < 0) || (scaledMask[3] < 0) || (scaledMask[1] == (scaledMask[3] % 2)));
			if (!IsAnyZero(scaledMask) && !preferPERMQ)
			{
				if ((depth == 0) && (rootOpc == X86ISD.SHUF128))
					return default;
				// Nothing to do!
				let shuffleVT = floatDomain ? MVT.v8f64 : MVT.v8i64;
				let v = MatchSHUF128(shuffleVT, loc, scaledMask, v1, v2, dag);
				if (v.IsValid)
					return dag.GetBitcast(rootVT, v);
			}
		}
		// Handle 128-bit lane shuffles of 256-bit vectors.
		if (rootVT.Is256BitVector && (numBaseMaskElts == 2))
		{
			// If the upper half is zeroable, then an extract+insert is more optimal
			// than using X86ISD::VPERM2X128. The insertion is free, even if it has to
			// zero the upper half.
			if (IsUndefOrZero(mask[1]))
			{
				if ((depth == 0) && (rootOpc == ISD.INSERT_SUBVECTOR))
					return default;
				// Nothing to do!
				res = CanonicalizeShuffleInput(rootVT, v1);
				res = Extract128BitVector(res, mask[0] * (numRootElts / 2), dag, loc);
				return WidenSubVector(res, mask[1] == cSentinelZero, subtarget, dag, loc, 256);
			}
			// If we're inserting the low subvector, an insert-subvector 'concat'
			// pattern is quicker than VPERM2X128.
			if ((baseMask[0] == 0) && ((baseMask[1] == 0) || (baseMask[1] == 2)) && !subtarget.HasAVX2)
			{
				if ((depth == 0) && (rootOpc == ISD.INSERT_SUBVECTOR))
					return default;
				// Nothing to do!
				let lo = CanonicalizeShuffleInput(rootVT, v1);
				var hi = CanonicalizeShuffleInput(rootVT, (baseMask[1] == 0) ? v1 : v2);
				hi = ExtractSubVector(hi, 0, dag, loc, 128);
				return InsertSubVector(lo, hi, numRootElts / 2, dag, loc, 128);
			}
			// Don't lower to VPERM2X128 here if we have AVX2+, prefer to use
			// VPERMQ/VPERMPD for unary shuffles unless we need to use the zeroing
			// feature.
			// Prefer blends for sequential shuffles unless we are optimizing for size.
			if (unaryShuffle && !(subtarget.HasAVX2 && IsUndefOrInRange(mask, 0, 2)) && (optForSize || !IsSequentialOrUndefOrZeroInRange(mask, 0, 2, 0)))
			{
				if ((depth == 0) && (rootOpc == X86ISD.VPERM2X128))
					return default;
				// Nothing to do!
				int permMask = 0;
				permMask |= ((mask[0] < 0) ? 0x8 : (mask[0] & 1)) << 0;
				permMask |= ((mask[1] < 0) ? 0x8 : (mask[1] & 1)) << 4;
				return dag.GetNode(X86ISD.VPERM2X128, loc, rootVT, CanonicalizeShuffleInput(rootVT, v1), dag.GetUndef(rootVT), dag.GetTargetConstant((uint64)permMask,
					loc, MVT.i8));
			}
			if ((depth == 0) && (rootOpc == X86ISD.SHUF128))
				return default;
			// Nothing to do!
			// TODO - handle AVX512VL cases with X86ISD::SHUF128.
			if (!unaryShuffle && !isMaskedShuffle)
			{
				// Prefer blends to X86ISD::VPERM2X128.
				if (!(((mask[0] == 0) && (mask[1] == 3)) || ((mask[0] == 2) && (mask[1] == 1))))
				{
					if ((depth == 0) && (rootOpc == X86ISD.VPERM2X128))
						return default;
					// Nothing to do!
					int permMask = 0;
					permMask |= (mask[0] & 3) << 0;
					permMask |= (mask[1] & 3) << 4;
					let lhs = IsInRange(mask[0], 0, 2) ? v1 : v2;
					let rhs = IsInRange(mask[1], 0, 2) ? v1 : v2;
					return dag.GetNode(X86ISD.VPERM2X128, loc, rootVT, CanonicalizeShuffleInput(rootVT, lhs), CanonicalizeShuffleInput(rootVT, rhs),
						dag.GetTargetConstant((uint64)permMask, loc, MVT.i8));
				}
			}
		}
		// For masks that have been widened to 128-bit elements or more,
		// narrow back down to 64-bit elements.
		if (baseMaskEltSizeInBits > 64)
		{
			int maskScale = baseMaskEltSizeInBits / 64;
			let scaledMask = scope List<int32>();
			VectorUtils.NarrowShuffleMaskElts(maskScale, mask, scaledMask);
			mask..Clear().AddRange(scaledMask);
		}
		// For masked shuffles, we're trying to match the root width for better
		// writemask folding, attempt to scale the mask.
		// TODO - variable shuffles might need this to be widened again.
		if (isMaskedShuffle && (numRootElts > mask.Count))
		{
			int maskScale = numRootElts / mask.Count;
			let scaledMask = scope List<int32>();
			VectorUtils.NarrowShuffleMaskElts(maskScale, mask, scaledMask);
			mask..Clear().AddRange(scaledMask);
		}
		let numMaskElts = mask.Count;
		int maskEltSizeInBits = rootSizeInBits / numMaskElts;
		let tli = dag.mTLI;
		// Determine the effective mask value type.
		floatDomain &= 32 <= maskEltSizeInBits;
		var maskVT = floatDomain ? MVT.FloatingPoint(maskEltSizeInBits) : MVT.Integer(maskEltSizeInBits);
		maskVT = MVT.Vector(maskVT, numMaskElts);
		// Only allow legal mask types.
		if (!tli.IsTypeLegal(maskVT))
			return default;
		// Attempt to match the mask against known shuffle patterns.
		MVT shuffleSrcVT = default;
		MVT shuffleVT = default;
		int32 shuffle = 0;
		int permuteImm = 0;
		// Which shuffle domains are permitted?
		// Permit domain crossing at higher combine depths.
		// TODO: Should we indicate which domain is preferred if both are allowed?
		let allowFloatDomain = floatDomain || (depth >= 3);
		let allowIntDomain = (!floatDomain || (depth >= 3)) && subtarget.HasSSE2 && (!maskVT.Is256BitVector || subtarget.HasAVX2);
		// Determine zeroable mask elements.
		APInt knownUndef = default;
		APInt knownZero = default;
		ResolveZeroablesFromTargetShuffle(mask, ref knownUndef, ref knownZero);
		let zeroable = knownUndef | knownZero;
		if (unaryShuffle)
		{
			// Attempt to match against broadcast-from-vector.
			// Limit AVX1 to cases where we're loading+broadcasting a scalar element.
			if ((subtarget.HasAVX2 || (subtarget.HasAVX && (32 <= maskEltSizeInBits))) && (!isMaskedShuffle || (numRootElts == numMaskElts)))
			{
				if (IsUndefOrEqual(mask, 0))
				{
					if ((v1.Type == maskVT) && (v1.Opcode == ISD.SCALAR_TO_VECTOR) && X86ISelHelpers.MayFoldLoad(v1[0], subtarget))
					{
						if ((depth == 0) && (rootOpc == X86ISD.VBROADCAST))
							return default;
						// Nothing to do!
						res = v1[0];
						res = dag.GetNode(X86ISD.VBROADCAST, loc, maskVT, res);
						return dag.GetBitcast(rootVT, res);
					}
					if (subtarget.HasAVX2)
					{
						if ((depth == 0) && (rootOpc == X86ISD.VBROADCAST))
							return default;
						// Nothing to do!
						res = CanonicalizeShuffleInput(maskVT, v1);
						res = dag.GetNode(X86ISD.VBROADCAST, loc, maskVT, res);
						return dag.GetBitcast(rootVT, res);
					}
				}
			}
			if (MatchUnaryShuffle(maskVT, mask, allowFloatDomain, allowIntDomain, v1, dag, subtarget, ref shuffle, ref shuffleSrcVT, ref shuffleVT) &&
				(!isMaskedShuffle || (numRootElts == shuffleVT.Count)))
			{
				if ((depth == 0) && (rootOpc == shuffle))
					return default;
				// Nothing to do!
				res = CanonicalizeShuffleInput(shuffleSrcVT, v1);
				res = dag.GetNode(shuffle, loc, shuffleVT, res);
				return dag.GetBitcast(rootVT, res);
			}
			if (MatchUnaryPermuteShuffle(maskVT, mask, zeroable, allowFloatDomain, allowIntDomain, dag, subtarget, ref shuffle, ref shuffleVT, ref permuteImm) &&
				(!isMaskedShuffle || (numRootElts == shuffleVT.Count)))
			{
				if ((depth == 0) && (rootOpc == shuffle))
					return default;
				// Nothing to do!
				res = CanonicalizeShuffleInput(shuffleVT, v1);
				res = dag.GetNode(shuffle, loc, shuffleVT, res, dag.GetTargetConstant((uint64)permuteImm, loc, MVT.i8));
				return dag.GetBitcast(rootVT, res);
			}
		}
		// Attempt to combine to INSERTPS, but only if the inserted element has come
		// from a scalar.
		// TODO: Handle other insertions here as well?
		if (!unaryShuffle && allowFloatDomain && (rootSizeInBits == 128) && subtarget.HasSSE41 &&
			!IsTargetShuffleEquivalent(maskVT, mask, int32[?](4, 1, 2, 3), dag))
		{
			if (maskEltSizeInBits == 32)
			{
				var srcV1 = v1;
				var srcV2 = v2;
				if (MatchShuffleAsInsertPS(ref srcV1, ref srcV2, ref permuteImm, zeroable, mask, dag) && (srcV2.Opcode == ISD.SCALAR_TO_VECTOR))
				{
					if ((depth == 0) && (rootOpc == X86ISD.INSERTPS))
						return default;
					// Nothing to do!
					res = dag.GetNode(X86ISD.INSERTPS, loc, MVT.v4f32, CanonicalizeShuffleInput(MVT.v4f32, srcV1), CanonicalizeShuffleInput(MVT.v4f32, srcV2),
						dag.GetTargetConstant((uint64)permuteImm, loc, MVT.i8));
					return dag.GetBitcast(rootVT, res);
				}
			}
			if ((maskEltSizeInBits == 64) && IsTargetShuffleEquivalent(maskVT, mask, int32[?](0, 2), dag) && (v2.Opcode == ISD.SCALAR_TO_VECTOR) &&
				(v2.ScalarBits <= 32))
			{
				if ((depth == 0) && (rootOpc == X86ISD.INSERTPS))
					return default;
				// Nothing to do!
				permuteImm = (2 << 4) | (0 << 0);
				res = dag.GetNode(X86ISD.INSERTPS, loc, MVT.v4f32, CanonicalizeShuffleInput(MVT.v4f32, v1), CanonicalizeShuffleInput(MVT.v4f32, v2),
					dag.GetTargetConstant((uint64)permuteImm, loc, MVT.i8));
				return dag.GetBitcast(rootVT, res);
			}
		}
		var newV1 = v1;
		// Save operands in case early exit happens.
		var newV2 = v2;
		if (MatchBinaryShuffle(maskVT, mask, allowFloatDomain, allowIntDomain, ref newV1, ref newV2, loc, dag, subtarget, ref shuffle, ref shuffleSrcVT,
			ref shuffleVT, unaryShuffle) && (!isMaskedShuffle || (numRootElts == shuffleVT.Count)))
		{
			if ((depth == 0) && (rootOpc == shuffle))
				return default;
			// Nothing to do!
			newV1 = CanonicalizeShuffleInput(shuffleSrcVT, newV1);
			newV2 = CanonicalizeShuffleInput(shuffleSrcVT, newV2);
			res = dag.GetNode(shuffle, loc, shuffleVT, newV1, newV2);
			return dag.GetBitcast(rootVT, res);
		}
		newV1 = v1;
		// Save operands in case early exit happens.
		newV2 = v2;
		if (MatchBinaryPermuteShuffle(maskVT, mask, zeroable, allowFloatDomain, allowIntDomain, ref newV1, ref newV2, loc, dag, subtarget, ref shuffle,
			ref shuffleVT, ref permuteImm) && (!isMaskedShuffle || (numRootElts == shuffleVT.Count)))
		{
			if ((depth == 0) && (rootOpc == shuffle))
				return default;
			// Nothing to do!
			newV1 = CanonicalizeShuffleInput(shuffleVT, newV1);
			newV2 = CanonicalizeShuffleInput(shuffleVT, newV2);
			res = dag.GetNode(shuffle, loc, shuffleVT, newV1, newV2, dag.GetTargetConstant((uint64)permuteImm, loc, MVT.i8));
			return dag.GetBitcast(rootVT, res);
		}
		// Typically from here on, we need an integer version of MaskVT.
		var intMaskVT = MVT.Integer(maskEltSizeInBits);
		intMaskVT = MVT.Vector(intMaskVT, numMaskElts);
		// Annoyingly, SSE4A instructions don't map into the above match helpers.
		if (subtarget.HasSSE4A && allowIntDomain && (rootSizeInBits == 128))
		{
			uint64 bitLen = 0;
			uint64 bitIdx = 0;
			if (MatchShuffleAsEXTRQ(intMaskVT, ref v1, ref v2, mask, ref bitLen, ref bitIdx, zeroable))
			{
				if ((depth == 0) && (rootOpc == X86ISD.EXTRQI))
					return default;
				// Nothing to do!
				v1 = CanonicalizeShuffleInput(intMaskVT, v1);
				res = dag.GetNode(X86ISD.EXTRQI, loc, intMaskVT, v1, dag.GetTargetConstant(bitLen, loc, MVT.i8), dag.GetTargetConstant(bitIdx, loc, MVT.i8));
				return dag.GetBitcast(rootVT, res);
			}
			if (MatchShuffleAsINSERTQ(intMaskVT, ref v1, ref v2, mask, ref bitLen, ref bitIdx))
			{
				if ((depth == 0) && (rootOpc == X86ISD.INSERTQI))
					return default;
				// Nothing to do!
				v1 = CanonicalizeShuffleInput(intMaskVT, v1);
				v2 = CanonicalizeShuffleInput(intMaskVT, v2);
				res = dag.GetNode(X86ISD.INSERTQI, loc, intMaskVT, v1, v2, dag.GetTargetConstant(bitLen, loc, MVT.i8), dag.GetTargetConstant(bitIdx, loc, MVT.i8));
				return dag.GetBitcast(rootVT, res);
			}
		}
		// Match shuffle against TRUNCATE patterns.
		if (allowIntDomain && (maskEltSizeInBits < 64) && subtarget.HasAVX512)
		{
			// Match against a VTRUNC instruction, accounting for src/dst sizes.
			if (MatchShuffleAsVTRUNC(ref shuffleSrcVT, ref shuffleVT, intMaskVT, mask, zeroable, subtarget))
			{
				let isTRUNCATE = shuffleVT.Count == shuffleSrcVT.Count;
				int32 opc = isTRUNCATE ? (int32)ISD.TRUNCATE : (int32)X86ISD.VTRUNC;
				if ((depth == 0) && (rootOpc == opc))
					return default;
				// Nothing to do!
				v1 = CanonicalizeShuffleInput(shuffleSrcVT, v1);
				res = dag.GetNode(opc, loc, shuffleVT, v1);
				if (shuffleVT.Bits < rootSizeInBits)
					res = WidenSubVector(res, true, subtarget, dag, loc, rootSizeInBits);
				return dag.GetBitcast(rootVT, res);
			}
			// Do we need a more general binary truncation pattern?
			if ((rootSizeInBits < 512) && ((rootVT.Is256BitVector && subtarget.UseAVX512Regs) || (rootVT.Is128BitVector && subtarget.HasVLX)) &&
				((maskEltSizeInBits > 8) || subtarget.HasBWI) && IsSequentialOrUndefInRange(mask, 0, numMaskElts, 0, 2))
			{
				// Bail if this was already a truncation or PACK node.
				// We sometimes fail to match PACK if we demand known undef elements.
				if ((depth == 0) && ((rootOpc == ISD.TRUNCATE) || (rootOpc == X86ISD.PACKSS) || (rootOpc == X86ISD.PACKUS)))
					return default;
				// Nothing to do!
				shuffleSrcVT = MVT.Integer(maskEltSizeInBits * 2);
				shuffleSrcVT = MVT.Vector(shuffleSrcVT, numMaskElts / 2);
				v1 = CanonicalizeShuffleInput(shuffleSrcVT, v1);
				v2 = CanonicalizeShuffleInput(shuffleSrcVT, v2);
				shuffleSrcVT = MVT.Integer(maskEltSizeInBits * 2);
				shuffleSrcVT = MVT.Vector(shuffleSrcVT, numMaskElts);
				res = dag.GetNode(ISD.CONCAT_VECTORS, loc, shuffleSrcVT, v1, v2);
				res = dag.GetNode(ISD.TRUNCATE, loc, intMaskVT, res);
				return dag.GetBitcast(rootVT, res);
			}
		}
		// Don't try to re-form single instruction chains under any circumstances now
		// that we've done encoding canonicalization for them.
		if (depth < 1)
			return default;
		int numVariableMasks = CountIf(srcNodes, scope (n) => IsTargetShuffleVariableMask(n.mOpcode));
		let hasSlowVariableMask = AnyOf(srcNodes, scope (n) => (n.mOpcode == X86ISD.VPERMV3) || (n.mOpcode == X86ISD.VPERMV));
		// Depth threshold above which we can efficiently use variable mask shuffles.
		int variableCrossLaneShuffleDepth = subtarget.HasFastVariableCrossLaneShuffle ? 1 : 2;
		int variablePerLaneShuffleDepth = subtarget.HasFastVariablePerLaneShuffle ? 1 : 2;
		allowVariableCrossLaneMask &= (depth >= variableCrossLaneShuffleDepth) || (numVariableMasks != 0);
		allowVariablePerLaneMask &= (depth >= variablePerLaneShuffleDepth) || (numVariableMasks != 0);
		// VPERM2W/VPERM2B are 3 uops on Skylake and Icelake so we require a
		// higher depth before combining them.
		int bwivpermv3ShuffleDepth = (variableCrossLaneShuffleDepth + 2) - numVariableMasks;
		let allowBWIVPERMV3 = (depth >= bwivpermv3ShuffleDepth) || hasSlowVariableMask;
		// If root was a VPERMV/VPERMV3 node, always allow a variable shuffle.
		if ((unaryShuffle && (rootOpc == X86ISD.VPERMV)) || (rootOpc == X86ISD.VPERMV3))
			allowVariableCrossLaneMask = allowVariablePerLaneMask = true;
		let maskContainsZeros = IsAnyZero(mask);
		if (Is128BitLaneCrossingShuffleMask(maskVT, mask))
		{
			// If we have a single input lane-crossing shuffle then lower to VPERMV.
			if (unaryShuffle && allowVariableCrossLaneMask && !maskContainsZeros)
			{
				if (subtarget.HasAVX2 && ((maskVT == MVT.v8f32) || (maskVT == MVT.v8i32)))
				{
					let vPermMask = GetConstVector(mask, intMaskVT, dag, loc, true);
					res = CanonicalizeShuffleInput(maskVT, v1);
					res = dag.GetNode(X86ISD.VPERMV, loc, maskVT, vPermMask, res);
					return dag.GetBitcast(rootVT, res);
				}
				// AVX512 variants (non-VLX will pad to 512-bit shuffles).
				if ((subtarget.HasAVX512 && ((maskVT == MVT.v8f64) || (maskVT == MVT.v8i64) || (maskVT == MVT.v16f32) || (maskVT == MVT.v16i32))) ||
					(subtarget.HasBWI && ((maskVT == MVT.v16i16) || (maskVT == MVT.v32i16))) || (subtarget.HasVBMI && ((maskVT == MVT.v32i8) || (maskVT == MVT.v64i8))))
				{
					v1 = CanonicalizeShuffleInput(maskVT, v1);
					v2 = dag.GetUndef(maskVT);
					res = LowerShuffleWithPERMV(loc, maskVT, mask, v1, v2, subtarget, dag);
					return dag.GetBitcast(rootVT, res);
				}
			}
			// Lower a unary+zero lane-crossing shuffle as VPERMV3 with a zero
			// vector as the second source (non-VLX will pad to 512-bit shuffles).
			if (unaryShuffle && allowVariableCrossLaneMask && ((subtarget.HasAVX512 &&
				((maskVT == MVT.v8f64) || (maskVT == MVT.v8i64) || (maskVT == MVT.v4f64) || (maskVT == MVT.v4i64) || (maskVT == MVT.v8f32) || (maskVT == MVT.v8i32) ||
				(maskVT == MVT.v16f32) || (maskVT == MVT.v16i32))) || (subtarget.HasBWI && allowBWIVPERMV3 &&
				((maskVT == MVT.v16i16) || (maskVT == MVT.v32i16))) || (subtarget.HasVBMI && allowBWIVPERMV3 && ((maskVT == MVT.v32i8) || (maskVT == MVT.v64i8)))))
			{
				// Adjust shuffle mask - replace cSentinelZero with second source index.
				for (int i = 0; i != numMaskElts; ++i)
				{
					if (mask[i] == cSentinelZero)
						mask[i] = (int32)(numMaskElts + i);
				}
				v1 = CanonicalizeShuffleInput(maskVT, v1);
				v2 = GetZeroVector(maskVT, subtarget, dag, loc);
				res = LowerShuffleWithPERMV(loc, maskVT, mask, v1, v2, subtarget, dag);
				return dag.GetBitcast(rootVT, res);
			}
			// If that failed and either input is extracted then try to combine as a
			// shuffle with the larger type.
			let wideShuffle = CombineX86ShuffleChainWithExtract(inputs, rootOpc, rootVT, baseMask, depth, srcNodes, allowVariableCrossLaneMask,
				allowVariablePerLaneMask, isMaskedShuffle, dag, loc, subtarget);
			if (wideShuffle.IsValid)
				return wideShuffle;
			// If we have a dual input lane-crossing shuffle then lower to VPERMV3,
			// (non-VLX will pad to 512-bit shuffles).
			if (allowVariableCrossLaneMask && !maskContainsZeros && ((subtarget.HasAVX512 &&
				((maskVT == MVT.v8f64) || (maskVT == MVT.v8i64) || (maskVT == MVT.v4f64) || (maskVT == MVT.v4i64) || (maskVT == MVT.v16f32) ||
				(maskVT == MVT.v16i32) || (maskVT == MVT.v8f32) || (maskVT == MVT.v8i32))) || (subtarget.HasBWI && allowBWIVPERMV3 &&
				((maskVT == MVT.v16i16) || (maskVT == MVT.v32i16))) || (subtarget.HasVBMI && allowBWIVPERMV3 && ((maskVT == MVT.v32i8) || (maskVT == MVT.v64i8)))))
			{
				v1 = CanonicalizeShuffleInput(maskVT, v1);
				v2 = CanonicalizeShuffleInput(maskVT, v2);
				res = LowerShuffleWithPERMV(loc, maskVT, mask, v1, v2, subtarget, dag);
				return dag.GetBitcast(rootVT, res);
			}
			return default;
		}
		// See if we can combine a single input shuffle with zeros to a bit-mask,
		// which is much simpler than any shuffle.
		if (unaryShuffle && maskContainsZeros && allowVariablePerLaneMask && IsSequentialOrUndefOrZeroInRange(mask, 0, numMaskElts, 0) &&
			tli.IsTypeLegal(maskVT))
		{
			let zero = APInt.Zero(maskEltSizeInBits);
			let allOnes = APInt.AllOnes(maskEltSizeInBits);
			var undefElts = APInt(numMaskElts, 0);
			let eltBits = scope List<APInt>()..Resize(numMaskElts, zero);
			for (int i = 0; i != numMaskElts; ++i)
			{
				let m = mask[i];
				if (m == cSentinelUndef)
				{
					undefElts.SetBit(i);
					continue;
				}
				if (m == cSentinelZero)
					continue;
				eltBits[i] = allOnes;
			}
			let bitMask = GetConstVector(eltBits, undefElts, maskVT, dag, loc);
			res = CanonicalizeShuffleInput(maskVT, v1);
			int32 andOpcode = maskVT.IsFloatingPoint ? (int32)X86ISD.FAND : (int32)ISD.AND;
			res = dag.GetNode(andOpcode, loc, maskVT, res, bitMask);
			return dag.GetBitcast(rootVT, res);
		}
		// If we have a single input shuffle with different shuffle patterns in the
		// the 128-bit lanes use the variable mask to VPERMILPS.
		// TODO Combine other mask types at higher depths.
		if (unaryShuffle && allowVariablePerLaneMask && !maskContainsZeros && (((maskVT == MVT.v8f32) && subtarget.HasAVX) || ((maskVT == MVT.v16f32) &&
			subtarget.HasAVX512)))
		{
			let vPermIdx = scope List<SDValue>();
			for (let m in mask)
			{
				let idx = (m < 0) ? dag.GetUndef(MVT.i32) : dag.GetConstant((uint64)(m % 4), loc, MVT.i32);
				vPermIdx.Add(idx);
			}
			let vPermMask = dag.GetBuildVector(intMaskVT, loc, vPermIdx);
			res = CanonicalizeShuffleInput(maskVT, v1);
			res = dag.GetNode(X86ISD.VPERMILPV, loc, maskVT, res, vPermMask);
			return dag.GetBitcast(rootVT, res);
		}
		// With XOP, binary shuffles of 128/256-bit floating point vectors can combine
		// to VPERMIL2PD/VPERMIL2PS.
		if (allowVariablePerLaneMask && subtarget.HasXOP && ((maskVT == MVT.v2f64) || (maskVT == MVT.v4f64) || (maskVT == MVT.v4f32) || (maskVT == MVT.v8f32)))
		{
			// VPERMIL2 Operation.
			// Bits[3] - Match Bit.
			// Bits[2:1] - (Per Lane) PD Shuffle Mask.
			// Bits[2:0] - (Per Lane) PS Shuffle Mask.
			int numLanes = maskVT.Bits / 128;
			int numEltsPerLane = numMaskElts / numLanes;
			let vPerm2Idx = scope List<int32>();
			int m2ZImm = 0;
			for (let m in mask)
			{
				if (m == cSentinelUndef)
				{
					vPerm2Idx.Add(-1);
					continue;
				}
				if (m == cSentinelZero)
				{
					m2ZImm = 2;
					vPerm2Idx.Add(8);
					continue;
				}
				int index = (m % numEltsPerLane) + ((m / numMaskElts) * numEltsPerLane);
				index = (maskVT.ScalarBits == 64) ? (index << 1) : index;
				vPerm2Idx.Add((int32)(index));
			}
			v1 = CanonicalizeShuffleInput(maskVT, v1);
			v2 = CanonicalizeShuffleInput(maskVT, v2);
			let vPerm2MaskOp = GetConstVector(vPerm2Idx, intMaskVT, dag, loc, true);
			res = dag.GetNode(X86ISD.VPERMIL2, loc, maskVT, v1, v2, vPerm2MaskOp, dag.GetTargetConstant((uint64)m2ZImm, loc, MVT.i8));
			return dag.GetBitcast(rootVT, res);
		}
		// If we have 3 or more shuffle instructions or a chain involving a variable
		// mask, we can replace them with a single PSHUFB instruction profitably.
		// Intel's manuals suggest only using PSHUFB if doing so replacing 5
		// instructions, but in practice PSHUFB tends to be *very* fast so we're
		// more aggressive.
		if (unaryShuffle && allowVariablePerLaneMask && ((rootVT.Is128BitVector && subtarget.HasSSSE3) || (rootVT.Is256BitVector &&
			subtarget.HasAVX2) || (rootVT.Is512BitVector && subtarget.HasBWI)))
		{
			let pshufbMask = scope List<SDValue>();
			int numBytes = rootVT.Bits / 8;
			int ratio = numBytes / numMaskElts;
			for (int i = 0; i < numBytes; ++i)
			{
				var m = mask[i / ratio];
				if (m == cSentinelUndef)
				{
					pshufbMask.Add(dag.GetUndef(MVT.i8));
					continue;
				}
				if (m == cSentinelZero)
				{
					pshufbMask.Add(dag.GetConstant(0x80, loc, MVT.i8));
					continue;
				}
				m = (int32)((ratio * m) + (i % ratio));
				pshufbMask.Add(dag.GetConstant((uint64)m, loc, MVT.i8));
			}
			let byteVT = MVT.Vector(MVT.i8, numBytes);
			res = CanonicalizeShuffleInput(byteVT, v1);
			let pshufbMaskOp = dag.GetBuildVector(byteVT, loc, pshufbMask);
			res = dag.GetNode(X86ISD.PSHUFB, loc, byteVT, res, pshufbMaskOp);
			return dag.GetBitcast(rootVT, res);
		}
		// With XOP, if we have a 128-bit binary input shuffle we can always combine
		// to VPPERM. We match the depth requirement of PSHUFB - VPPERM is never
		// slower than PSHUFB on targets that support both.
		if (allowVariablePerLaneMask && rootVT.Is128BitVector && subtarget.HasXOP)
		{
			// VPPERM Mask Operation
			// Bits[4:0] - Byte Index (0 - 31)
			// Bits[7:5] - Permute Operation (0 - Source byte, 4 - ZERO)
			let vppermMask = scope List<SDValue>();
			int numBytes = 16;
			int ratio = numBytes / numMaskElts;
			for (int i = 0; i < numBytes; ++i)
			{
				var m = mask[i / ratio];
				if (m == cSentinelUndef)
				{
					vppermMask.Add(dag.GetUndef(MVT.i8));
					continue;
				}
				if (m == cSentinelZero)
				{
					vppermMask.Add(dag.GetConstant(0x80, loc, MVT.i8));
					continue;
				}
				m = (int32)((ratio * m) + (i % ratio));
				vppermMask.Add(dag.GetConstant((uint64)m, loc, MVT.i8));
			}
			let byteVT = MVT.v16i8;
			v1 = CanonicalizeShuffleInput(byteVT, v1);
			v2 = CanonicalizeShuffleInput(byteVT, v2);
			let vppermMaskOp = dag.GetBuildVector(byteVT, loc, vppermMask);
			res = dag.GetNode(X86ISD.VPPERM, loc, byteVT, v1, v2, vppermMaskOp);
			return dag.GetBitcast(rootVT, res);
		}
		// If that failed and either input is extracted then try to combine as a
		// shuffle with the larger type.
		let wideShuffle = CombineX86ShuffleChainWithExtract(inputs, rootOpc, rootVT, baseMask, depth, srcNodes, allowVariableCrossLaneMask,
			allowVariablePerLaneMask, isMaskedShuffle, dag, loc, subtarget);
		if (wideShuffle.IsValid)
			return wideShuffle;
		// If we have a dual input shuffle then lower to VPERMV3,
		// (non-VLX will pad to 512-bit shuffles)
		if (!unaryShuffle && allowVariablePerLaneMask && !maskContainsZeros && ((subtarget.HasAVX512 &&
			((maskVT == MVT.v2f64) || (maskVT == MVT.v4f64) || (maskVT == MVT.v8f64) || (maskVT == MVT.v2i64) || (maskVT == MVT.v4i64) || (maskVT == MVT.v8i64) ||
			(maskVT == MVT.v4f32) || (maskVT == MVT.v4i32) || (maskVT == MVT.v8f32) || (maskVT == MVT.v8i32) || (maskVT == MVT.v16f32) ||
			(maskVT == MVT.v16i32))) || (subtarget.HasBWI && allowBWIVPERMV3 &&
			((maskVT == MVT.v8i16) || (maskVT == MVT.v16i16) || (maskVT == MVT.v32i16))) || (subtarget.HasVBMI && allowBWIVPERMV3 &&
			((maskVT == MVT.v16i8) || (maskVT == MVT.v32i8) || (maskVT == MVT.v64i8)))))
		{
			v1 = CanonicalizeShuffleInput(maskVT, v1);
			v2 = CanonicalizeShuffleInput(maskVT, v2);
			res = LowerShuffleWithPERMV(loc, maskVT, mask, v1, v2, subtarget, dag);
			return dag.GetBitcast(rootVT, res);
		}
		// Failed to find any combines.
		return default;
	}
}
