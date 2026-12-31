// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (truncations)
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
	/// Helper to recursively truncate vector elements in half with PACKSS/PACKUS.
	/// It makes use of the fact that vectors with enough leading sign/zero bits
	/// prevent the PACKSS/PACKUS from saturating the results.
	/// AVX2 (Int256) sub-targets require extra shuffling as the PACK*S operates
	/// within each 128-bit lane.
	static SDValue TruncateVectorWithPACK(int32 opcode, EVT dstVT, SDValue inValue, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		var inValue;
		// Requires SSE2 for PACKSS (SSE41 PACKUSDW is handled below).
		if (!subtarget.HasSSE2)
			return default;
		let srcVT = inValue.Type;
		// No truncation required, we might get here due to recursive calls.
		if (srcVT == dstVT)
			return inValue;
		let numElems = srcVT.Count;
		if ((numElems < 2) || !MathExtras.IsPowerOf2((uint32)numElems))
			return default;
		int dstSizeInBits = dstVT.Bits;
		int srcSizeInBits = srcVT.Bits;
		let ctx = dag.mContext;
		let packedSVT = EVT.Integer(srcVT.ScalarBits / 2);
		let packedVT = EVT.Vector(packedSVT, numElems);
		// Pack to the largest type possible:
		// vXi64/vXi32 -> PACK*SDW and vXi16 -> PACK*SWB.
		var inVT = MVT.i16;
		var outVT = MVT.i8;
		if ((srcVT.ScalarBits > 16) && ((opcode == X86ISD.PACKSS) || subtarget.HasSSE41))
		{
			inVT = MVT.i32;
			outVT = MVT.i16;
		}
		// Sub-128-bit truncation - widen to 128-bit src and pack in the lower half.
		// On pre-AVX512, pack the src in both halves to help value tracking.
		if (srcSizeInBits <= 128)
		{
			inVT = MVT.Vector(inVT, 128 / inVT.Bits);
			outVT = MVT.Vector(outVT, 128 / outVT.Bits);
			inValue = WidenSubVector(inValue, false, subtarget, dag, loc, 128);
			let lhs = dag.GetBitcast(inVT, inValue);
			let rhs = subtarget.HasAVX512 ? dag.GetUndef(inVT) : lhs;
			var res = dag.GetNode(opcode, loc, outVT, lhs, rhs);
			res = ExtractSubVector(res, 0, dag, loc, srcSizeInBits / 2);
			res = dag.GetBitcast(packedVT, res);
			return TruncateVectorWithPACK(opcode, dstVT, res, loc, dag, subtarget);
		}
		// Split lower/upper subvectors.
		SDValue lo = default;
		SDValue hi = default;
		(lo, hi) = SplitVector(inValue, dag, loc);
		// If Hi is undef, then don't bother packing it and widen the result instead.
		if (hi.IsUndef)
		{
			let dstHalfVT = dstVT.HalfCount;
			let res = TruncateVectorWithPACK(opcode, dstHalfVT, lo, loc, dag, subtarget);
			if (res.IsValid)
				return WidenSubVector(res, false, subtarget, dag, loc, dstSizeInBits);
		}
		int subSizeInBits = srcSizeInBits / 2;
		inVT = MVT.Vector(inVT, subSizeInBits / inVT.Bits);
		outVT = MVT.Vector(outVT, subSizeInBits / outVT.Bits);
		// 256bit -> 128bit truncate - PACK lower/upper 128-bit subvectors.
		if (srcVT.Is256BitVector && dstVT.Is128BitVector)
		{
			lo = dag.GetBitcast(inVT, lo);
			hi = dag.GetBitcast(inVT, hi);
			let res = dag.GetNode(opcode, loc, outVT, lo, hi);
			return dag.GetBitcast(dstVT, res);
		}
		// AVX2: 512bit -> 256bit truncate - PACK lower/upper 256-bit subvectors.
		// AVX2: 512bit -> 128bit truncate - PACK(PACK, PACK).
		if (srcVT.Is512BitVector && subtarget.HasInt256)
		{
			lo = dag.GetBitcast(inVT, lo);
			hi = dag.GetBitcast(inVT, hi);
			var res = dag.GetNode(opcode, loc, outVT, lo, hi);
			// 256-bit PACK(ARG0, ARG1) leaves us with ((LO0,LO1),(HI0,HI1)),
			// so we need to shuffle to get ((LO0,HI0),(LO1,HI1)).
			// Scale shuffle mask to avoid bitcasts and help ComputeNumSignBits.
			let mask = scope List<int32>();
			int scale = 64 / outVT.ScalarBits;
			VectorUtils.NarrowShuffleMaskElts(scale, int32[?](0, 2, 1, 3), mask);
			res = dag.GetVectorShuffle(outVT, loc, res, res, mask);
			if (dstVT.Is256BitVector)
				return dag.GetBitcast(dstVT, res);
			// If 512bit -> 128bit truncate another stage.
			res = dag.GetBitcast(packedVT, res);
			return TruncateVectorWithPACK(opcode, dstVT, res, loc, dag, subtarget);
		}
		// Recursively pack lower/upper subvectors, concat result and pack again.
		if (packedVT.Is128BitVector)
		{
			// Avoid CONCAT_VECTORS on sub-128bit nodes as these can fail after
			// type legalization.
			let res = TruncateVectorWithPACK(opcode, packedVT, inValue, loc, dag, subtarget);
			return TruncateVectorWithPACK(opcode, dstVT, res, loc, dag, subtarget);
		}
		let halfPackedVT = EVT.Vector(packedSVT, numElems / 2);
		lo = TruncateVectorWithPACK(opcode, halfPackedVT, lo, loc, dag, subtarget);
		hi = TruncateVectorWithPACK(opcode, halfPackedVT, hi, loc, dag, subtarget);
		let res = dag.GetNode(ISD.CONCAT_VECTORS, loc, packedVT, lo, hi);
		return TruncateVectorWithPACK(opcode, dstVT, res, loc, dag, subtarget);
	}

	/// Truncate using inreg zero extension (AND mask) and X86ISD::PACKUS.
	/// e.g. trunc <8 x i32> X to <8 x i16> -->
	/// MaskX = X & 0xffff (clear high bits to prevent saturation)
	/// packus (extract_subv MaskX, 0), (extract_subv MaskX, 1)
	static SDValue TruncateVectorWithPACKUS(EVT dstVT, SDValue inValue, SDLoc loc, X86Subtarget subtarget, SelectionDAG dag)
	{
		var inValue;
		inValue = dag.GetZeroExtendInReg(inValue, loc, dstVT);
		return TruncateVectorWithPACK(X86ISD.PACKUS, dstVT, inValue, loc, dag, subtarget);
	}

	/// Truncate using inreg sign extension and X86ISD::PACKSS.
	static SDValue TruncateVectorWithPACKSS(EVT dstVT, SDValue inValue, SDLoc loc, X86Subtarget subtarget, SelectionDAG dag)
	{
		var inValue;
		let srcVT = inValue.Type;
		inValue = dag.GetNode(ISD.SIGN_EXTEND_INREG, loc, srcVT, inValue, dag.GetValueType(dstVT));
		return TruncateVectorWithPACK(X86ISD.PACKSS, dstVT, inValue, loc, dag, subtarget);
	}

	/// Helper to determine if \p In truncated to \p DstVT has the necessary
	/// signbits / leading zero bits to be truncated with PACKSS / PACKUS,
	/// possibly by converting a SRL node to SRA for sign extension.
	static SDValue MatchTruncateWithPACK(ref int32 packOpcode, EVT dstVT, SDValue inValue, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget,
		SDNodeFlags flags = default)
	{
		// Requires SSE2.
		if (!subtarget.HasSSE2)
			return default;
		let srcVT = inValue.Type;
		let dstSVT = dstVT.Scalar;
		let srcSVT = srcVT.Scalar;
		int numDstEltBits = dstSVT.Bits;
		int numSrcEltBits = srcSVT.Bits;
		// Check we have a truncation suited for PACKSS/PACKUS.
		if (!(((srcSVT == MVT.i16) || (srcSVT == MVT.i32) || (srcSVT == MVT.i64)) && ((dstSVT == MVT.i8) || (dstSVT == MVT.i16) || (dstSVT == MVT.i32))))
			return default;
		let numStages = MathExtras.Log2((uint32)(numSrcEltBits / numDstEltBits));
		// Truncation from 128-bit to vXi32 can be better handled with PSHUFD.
		// Truncation to sub-64-bit vXi16 can be better handled with PSHUFD/PSHUFLW.
		// Truncation from v2i64 to v2i8 can be better handled with PSHUFB.
		if (((dstSVT == MVT.i32) && (srcVT.Bits <= 128)) || ((dstSVT == MVT.i16) && (srcVT.Bits <= (64 * numStages))) || ((dstVT == MVT.v2i8) &&
			(srcVT == MVT.v2i64) && subtarget.HasSSSE3))
			return default;
		// Prefer to lower v4i64 -> v4i32 as a shuffle unless we can cheaply
		// split this for packing.
		if ((srcVT == MVT.v4i64) && (dstVT == MVT.v4i32) && !IsFreeToSplitVector(inValue, dag) &&
			(!subtarget.HasAVX || (dag.ComputeNumSignBits(inValue) != 64)))
			return default;
		// Don't truncate AVX512 targets as multiple PACK nodes stages.
		if (subtarget.HasAVX512 && (numStages > 1))
			return default;
		let numPackedSignBits = Math.Min(numDstEltBits, 16);
		int numPackedZeroBits = subtarget.HasSSE41 ? numPackedSignBits : 8;
		// Truncate with PACKUS if we are truncating a vector with leading zero
		// bits that extend all the way to the packed/truncated value.
		// e.g. Masks, zext_in_reg, etc.
		// Pre-SSE41 we can only use PACKUSWB.
		let known = dag.ComputeKnownBits(inValue);
		if ((flags.Has(.NoUnsignedWrap) && (numDstEltBits <= numPackedZeroBits)) || ((numSrcEltBits - numPackedZeroBits) <= known.CountMinLeadingZeros))
		{
			packOpcode = X86ISD.PACKUS;
			return inValue;
		}
		// Truncate with PACKSS if we are truncating a vector with sign-bits
		// that extend all the way to the packed/truncated value.
		// e.g. Comparison result, sext_in_reg, etc.
		let numSignBits = dag.ComputeNumSignBits(inValue);
		// Don't use PACKSS for vXi64 -> vXi32 truncations unless we're dealing with
		// a sign splat (or AVX512 VPSRAQ support). ComputeNumSignBits struggles to
		// see through BITCASTs later on and combines/simplifications can't then use
		// it.
		if ((dstSVT == MVT.i32) && (numSignBits != numSrcEltBits) && !subtarget.HasAVX512)
			return default;
		int minSignBits = numSrcEltBits - numPackedSignBits;
		if ((flags.Has(.NoSignedWrap) && (dstSVT != MVT.i32)) || (minSignBits < numSignBits))
		{
			packOpcode = X86ISD.PACKSS;
			return inValue;
		}
		// If we have a srl that only generates signbits that we will discard in
		// the truncation then we can use PACKSS by converting the srl to a sra.
		// SimplifyDemandedBits often relaxes sra to srl so we need to reverse it.
		if ((inValue.Opcode == ISD.SRL) && inValue.mNode.HasOneUse)
		{
			let shAmt = dag.GetValidShiftAmount(inValue);
			if (shAmt.HasValue)
			{
				if (shAmt.Value == minSignBits)
				{
					packOpcode = X86ISD.PACKSS;
					return dag.GetNode(ISD.SRA, loc, srcVT, inValue.mNode.Operands);
				}
			}
		}
		return default;
	}

	/// This function lowers a vector truncation of 'extended sign-bits' or
	/// 'extended zero-bits' values.
	/// vXi16/vXi32/vXi64 to vXi8/vXi16/vXi32 into X86ISD::PACKSS/PACKUS operations.
	static SDValue LowerTruncateVecPackWithSignBits(MVT dstVT, SDValue inValue, SDLoc loc, X86Subtarget subtarget, SelectionDAG dag,
		SDNodeFlags flags = default)
	{
		let srcVT = inValue.SimpleType;
		let dstSVT = dstVT.Scalar;
		let srcSVT = srcVT.Scalar;
		if (!(((srcSVT == MVT.i16) || (srcSVT == MVT.i32) || (srcSVT == MVT.i64)) && ((dstSVT == MVT.i8) || (dstSVT == MVT.i16) || (dstSVT == MVT.i32))))
			return default;
		// If the upper half of the source is undef, then attempt to split and
		// only truncate the lower half.
		if (dstVT.Bits >= 128)
		{
			let lo = IsUpperSubvectorUndef(inValue, loc, dag);
			if (lo.IsValid)
			{
				let dstHalfVT = dstVT.HalfCount;
				let res = LowerTruncateVecPackWithSignBits(dstHalfVT, lo, loc, subtarget, dag);
				if (res.IsValid)
					return WidenSubVector(res, false, subtarget, dag, loc, dstVT.Bits);
			}
		}
		int32 packOpcode = 0;
		let src = MatchTruncateWithPACK(ref packOpcode, dstVT, inValue, loc, dag, subtarget, flags);
		if (src.IsValid)
			return TruncateVectorWithPACK(packOpcode, dstVT, src, loc, dag, subtarget);
		return default;
	}

	/// This function lowers a vector truncation from vXi32/vXi64 to vXi8/vXi16 into
	/// X86ISD::PACKUS/X86ISD::PACKSS operations.
	static SDValue LowerTruncateVecPack(MVT dstVT, SDValue inValue, SDLoc loc, X86Subtarget subtarget, SelectionDAG dag)
	{
		let srcVT = inValue.SimpleType;
		let dstSVT = dstVT.Scalar;
		let srcSVT = srcVT.Scalar;
		let numElems = dstVT.Count;
		if (!(((srcSVT == MVT.i16) || (srcSVT == MVT.i32) || (srcSVT == MVT.i64)) && ((dstSVT == MVT.i8) || (dstSVT == MVT.i16)) &&
			MathExtras.IsPowerOf2((uint32)numElems) && (numElems >= 8)))
			return default;
		// SSSE3's pshufb results in less instructions in the cases below.
		if (subtarget.HasSSSE3 && (numElems == 8))
		{
			if (srcSVT == MVT.i16)
				return default;
			if ((srcSVT == MVT.i32) && ((dstSVT == MVT.i8) || !subtarget.HasSSE41))
				return default;
		}
		// If the upper half of the source is undef, then attempt to split and
		// only truncate the lower half.
		if (dstVT.Bits >= 128)
		{
			let lo = IsUpperSubvectorUndef(inValue, loc, dag);
			if (lo.IsValid)
			{
				let dstHalfVT = dstVT.HalfCount;
				let res = LowerTruncateVecPack(dstHalfVT, lo, loc, subtarget, dag);
				if (res.IsValid)
					return WidenSubVector(res, false, subtarget, dag, loc, dstVT.Bits);
			}
		}
		// SSE2 provides PACKUS for only 2 x v8i16 -> v16i8 and SSE4.1 provides PACKUS
		// for 2 x v4i32 -> v8i16. For SSSE3 and below, we need to use PACKSS to
		// truncate 2 x v4i32 to v8i16.
		if (subtarget.HasSSE41 || (dstSVT == MVT.i8))
			return TruncateVectorWithPACKUS(dstVT, inValue, loc, subtarget, dag);
		if ((srcSVT == MVT.i16) || (srcSVT == MVT.i32))
			return TruncateVectorWithPACKSS(dstVT, inValue, loc, subtarget, dag);
		// Special case vXi64 -> vXi16, shuffle to vXi32 and then use PACKSS.
		if ((dstSVT == MVT.i16) && (srcSVT == MVT.i64))
		{
			let truncVT = MVT.Vector(MVT.i32, numElems);
			let trunc = dag.GetNode(ISD.TRUNCATE, loc, truncVT, inValue);
			return TruncateVectorWithPACKSS(dstVT, trunc, loc, subtarget, dag);
		}
		return default;
	}

	static SDValue LowerTruncateVecI1(SDValue op, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = op.SimpleType;
		var inValue = op[0];
		var inVT = inValue.SimpleType;
		// Shift LSB to MSB and use VPMOVB/W2M or TESTD/Q.
		int shiftInx = inVT.ScalarBits - 1;
		if (inVT.ScalarBits <= 16)
		{
			if (subtarget.HasBWI)
			{
				// legal, will go to VPMOVB2M, VPMOVW2M
				if (dag.ComputeNumSignBits(inValue) < inVT.ScalarBits)
				{
					// We need to shift to get the lsb into sign position.
					// Shift packed bytes not supported natively, bitcast to word
					let extVT = MVT.Vector(MVT.i16, inVT.Bits / 16);
					inValue = dag.GetNode(ISD.SHL, loc, extVT, dag.GetBitcast(extVT, inValue), dag.GetConstant((uint64)shiftInx, loc, extVT));
					inValue = dag.GetBitcast(inVT, inValue);
				}
				return dag.GetSetCC(loc, type, dag.GetConstant(0, loc, inVT), inValue, CondCode.SETGT);
			}
			// Use TESTD/Q, extended vector to packed dword/qword.
			let numElts = inVT.Count;
			// We need to change to a wider element type that we have support for.
			// For 8 element vectors this is easy, we either extend to v8i32 or v8i64.
			// For 16 element vectors we extend to v16i32 unless we are explicitly
			// trying to avoid 512-bit vectors. If we are avoiding 512-bit vectors
			// we need to split into two 8 element vectors which we can extend to v8i32,
			// truncate and concat the results. There's an additional complication if
			// the original type is v16i8. In that case we can't split the v16i8
			// directly, so we need to shuffle high elements to low and use
			// sign_extend_vector_inreg.
			if ((numElts == 16) && !subtarget.CanExtendTo512DQ)
			{
				SDValue lo = default;
				SDValue hi = default;
				if (inVT == MVT.v16i8)
				{
					lo = dag.GetNode(ISD.SIGN_EXTEND_VECTOR_INREG, loc, MVT.v8i32, inValue);
					hi = dag.GetVectorShuffle(inVT, loc, inValue, inValue, int32[?](8, 9, 10, 11, 12, 13, 14, 15, -1, -1, -1, -1, -1, -1, -1, -1));
					hi = dag.GetNode(ISD.SIGN_EXTEND_VECTOR_INREG, loc, MVT.v8i32, hi);
				}
				else
				{
					lo = Extract128BitVector(inValue, 0, dag, loc);
					hi = Extract128BitVector(inValue, 8, dag, loc);
				}
				// We're split now, just emit two truncates and a concat. The two
				// truncates will trigger legalization to come back to this function.
				lo = dag.GetNode(ISD.TRUNCATE, loc, MVT.v8i1, lo);
				hi = dag.GetNode(ISD.TRUNCATE, loc, MVT.v8i1, hi);
				return dag.GetNode(ISD.CONCAT_VECTORS, loc, type, lo, hi);
			}
			// We either have 8 elements or we're allowed to use 512-bit vectors.
			// If we have VLX, we want to use the narrowest vector that can get the
			// job done so we use vXi32.
			let eltVT = subtarget.HasVLX ? MVT.i32 : MVT.Integer(512 / numElts);
			let extVT = MVT.Vector(eltVT, numElts);
			inValue = dag.GetNode(ISD.SIGN_EXTEND, loc, extVT, inValue);
			inVT = extVT;
			shiftInx = inVT.ScalarBits - 1;
		}
		if (dag.ComputeNumSignBits(inValue) < inVT.ScalarBits)
		{
			// We need to shift to get the lsb into sign position.
			inValue = dag.GetNode(ISD.SHL, loc, inVT, inValue, dag.GetConstant((uint64)shiftInx, loc, inVT));
		}
		// If we have DQI, emit a pattern that will be iseled as vpmovq2m/vpmovd2m.
		if (subtarget.HasDQI)
			return dag.GetSetCC(loc, type, dag.GetConstant(0, loc, inVT), inValue, CondCode.SETGT);
		return dag.GetSetCC(loc, type, inValue, dag.GetConstant(0, loc, inVT), CondCode.SETNE);
	}

	SDValue LowerTRUNCATE(SDValue op, SelectionDAG dag)
	{
		SDLoc loc = op;
		let type = op.SimpleType;
		var inValue = op[0];
		let inVT = inValue.SimpleType;
		// If we're called by the type legalizer, handle a few cases.
		let tli = dag.mTLI;
		if (!tli.IsTypeLegal(type) || !tli.IsTypeLegal(inVT))
		{
			if (((inVT == MVT.v8i64) || (inVT == MVT.v16i32) || (inVT == MVT.v16i64)) && type.Is128BitVector && mSubtarget.HasAVX512)
			{
				// The default behavior is to truncate one step, concatenate, and then
				// truncate the remainder. We'd rather produce two 64-bit results and
				// concatenate those.
				SDValue lo = default;
				SDValue hi = default;
				(lo, hi) = dag.SplitVector(inValue, loc);
				EVT loVT = default;
				EVT hiVT = default;
				(loVT, hiVT) = dag.GetSplitDestVTs(type);
				lo = dag.GetNode(ISD.TRUNCATE, loc, loVT, lo);
				hi = dag.GetNode(ISD.TRUNCATE, loc, hiVT, hi);
				return dag.GetNode(ISD.CONCAT_VECTORS, loc, type, lo, hi);
			}
			// Pre-AVX512 (or prefer-256bit) see if we can make use of PACKSS/PACKUS.
			if (!mSubtarget.HasAVX512 || (inVT.Is512BitVector && type.Is256BitVector))
			{
				let signPack = LowerTruncateVecPackWithSignBits(type, inValue, loc, mSubtarget, dag, op.mNode.mFlags);
				if (signPack.IsValid)
					return signPack;
			}
			// Pre-AVX512 see if we can make use of PACKSS/PACKUS.
			if (!mSubtarget.HasAVX512)
				return LowerTruncateVecPack(type, inValue, loc, mSubtarget, dag);
			// Otherwise let default legalization handle it.
			return default;
		}
		if (type.Scalar == MVT.i1)
			return LowerTruncateVecI1(op, loc, dag, mSubtarget);
		// Attempt to truncate with PACKUS/PACKSS even on AVX512 if we'd have to
		// concat from subvectors to use VPTRUNC etc.
		if (!mSubtarget.HasAVX512 || IsFreeToSplitVector(inValue, dag))
		{
			let signPack = LowerTruncateVecPackWithSignBits(type, inValue, loc, mSubtarget, dag, op.mNode.mFlags);
			if (signPack.IsValid)
				return signPack;
		}
		// vpmovqb/w/d, vpmovdb/w, vpmovwb
		if (mSubtarget.HasAVX512)
		{
			if ((inVT == MVT.v32i16) && !mSubtarget.HasBWI)
				return SplitVectorIntUnary(op, dag, loc);
			// word to byte only under BWI. Otherwise we have to promoted to v16i32
			// and then truncate that. But we should only do that if we haven't been
			// asked to avoid 512-bit vectors. The actual promotion to v16i32 will be
			// handled by isel patterns.
			if ((inVT != MVT.v16i16) || mSubtarget.HasBWI || mSubtarget.CanExtendTo512DQ)
				return op;
		}
		// Handle truncation of V256 to V128 using shuffles.
		if ((type == MVT.v4i32) && (inVT == MVT.v4i64))
		{
			// On AVX2, v4i64 -> v4i32 becomes VPERMD.
			if (mSubtarget.HasInt256)
			{
				const int32[?] shufMask = .(0, 2, 4, 6, -1, -1, -1, -1);
				inValue = dag.GetBitcast(MVT.v8i32, inValue);
				inValue = dag.GetVectorShuffle(MVT.v8i32, loc, inValue, inValue, shufMask);
				return dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, inValue, dag.GetVectorIdxConstant(0, loc));
			}
			let opLo = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, MVT.v2i64, inValue, dag.GetVectorIdxConstant(0, loc));
			let opHi = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, MVT.v2i64, inValue, dag.GetVectorIdxConstant(2, loc));
			const int32[?] shufMask = .(0, 2, 4, 6);
			return dag.GetVectorShuffle(type, loc, dag.GetBitcast(MVT.v4i32, opLo), dag.GetBitcast(MVT.v4i32, opHi), shufMask);
		}
		if ((type == MVT.v8i16) && (inVT == MVT.v8i32))
		{
			// On AVX2, v8i32 -> v8i16 becomes PSHUFB.
			if (mSubtarget.HasInt256)
			{
				// The PSHUFB mask:
				const int32[?] shufMask1 = .(0, 1, 4, 5, 8, 9, 12, 13, -1, -1, -1, -1, -1, -1, -1, -1, 16, 17, 20, 21, 24, 25, 28, 29, -1, -1, -1, -1, -1, -1, -1, -1);
				inValue = dag.GetBitcast(MVT.v32i8, inValue);
				inValue = dag.GetVectorShuffle(MVT.v32i8, loc, inValue, inValue, shufMask1);
				inValue = dag.GetBitcast(MVT.v4i64, inValue);
				const int32[?] shufMask2 = .(0, 2, -1, -1);
				inValue = dag.GetVectorShuffle(MVT.v4i64, loc, inValue, inValue, shufMask2);
				inValue = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, MVT.v2i64, inValue, dag.GetVectorIdxConstant(0, loc));
				return dag.GetBitcast(MVT.v8i16, inValue);
			}
			return mSubtarget.HasSSE41 ? TruncateVectorWithPACKUS(type, inValue, loc, mSubtarget, dag) : TruncateVectorWithPACKSS(type, inValue, loc, mSubtarget,
				dag);
		}
		if ((type == MVT.v16i8) && (inVT == MVT.v16i16))
			return TruncateVectorWithPACKUS(type, inValue, loc, mSubtarget, dag);
		Runtime.FatalError("All 256->128 cases should have been handled above!");
	}
}
