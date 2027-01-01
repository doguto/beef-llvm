// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (nodes with results of illegal types)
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
	/// Replace a node with an illegal result type with a new node built out of
	/// custom code.
	public override void ReplaceNodeResults(SDNode n, List<SDValue> results, SelectionDAG dag)
	{
		SDLoc loc = n;
		int32 opc = n.mOpcode;
		switch (opc)
		{
		case X86ISD.CVTPH2PS:
			let type = n.GetType(0);
			SDValue lo = default;
			SDValue hi = default;
			(lo, hi) = dag.SplitVectorOperand(n, 0);
			EVT loVT = default;
			EVT hiVT = default;
			(loVT, hiVT) = dag.GetSplitDestVTs(type);
			lo = dag.GetNode(X86ISD.CVTPH2PS, loc, loVT, lo);
			hi = dag.GetNode(X86ISD.CVTPH2PS, loc, hiVT, hi);
			let res = dag.GetNode(ISD.CONCAT_VECTORS, loc, type, lo, hi);
			results.Add(res);
			return;
		case X86ISD.STRICT_CVTPH2PS:
			let type = n.GetType(0);
			SDValue lo = default;
			SDValue hi = default;
			(lo, hi) = dag.SplitVectorOperand(n, 1);
			EVT loVT = default;
			EVT hiVT = default;
			(loVT, hiVT) = dag.GetSplitDestVTs(type);
			lo = dag.GetNode(X86ISD.STRICT_CVTPH2PS, loc, EVT[?](loVT, MVT.Other), SDValue[?](n[0], lo));
			hi = dag.GetNode(X86ISD.STRICT_CVTPH2PS, loc, EVT[?](hiVT, MVT.Other), SDValue[?](n[0], hi));
			let chain = dag.GetNode(ISD.TokenFactor, loc, MVT.Other, lo.GetValue(1), hi.GetValue(1));
			let res = dag.GetNode(ISD.CONCAT_VECTORS, loc, type, lo, hi);
			results.Add(res);
			results.Add(chain);
			return;
		case X86ISD.CVTPS2PH:
			results.Add(LowerCVTPS2PH(SDValue(n, 0), dag));
			return;
		case ISD.AND, ISD.OR, ISD.XOR:
			let n0 = n[0];
			let n1 = n[1];
			let type = n.GetType(0);
			// See if this is free to perform on the FPU to avoid splitting.
			let vecVT = MVT.Vector(MVT.i64, type.Bits / 64);
			if (!MayFoldIntoVector(n0, mSubtarget) || !MayFoldIntoVector(n1, mSubtarget))
				return;
			let op = dag.GetNode(opc, loc, vecVT, dag.GetBitcast(vecVT, n0), dag.GetBitcast(vecVT, n1));
			results.Add(dag.GetBitcast(type, op));
			return;
		case ISD.CTPOP:
			// If we have at most 32 active bits, then perform as i32 CTPOP.
			// TODO: Perform this in generic legalizer?
			let known = dag.ComputeKnownBits(n[0]);
			let lz = known.CountMinLeadingZeros;
			let tz = known.CountMinTrailingZeros;
			if ((lz + tz) >= 32)
			{
				var op = dag.GetNode(ISD.SRL, loc, MVT.i64, n[0], dag.GetShiftAmountConstant((uint64)tz, MVT.i64, loc));
				op = dag.GetNode(ISD.TRUNCATE, loc, MVT.i32, op);
				op = dag.GetNode(ISD.CTPOP, loc, MVT.i32, op);
				op = dag.GetNode(ISD.ZERO_EXTEND, loc, MVT.i64, op);
				results.Add(op);
				return;
			}
			// Use a v2i64 if possible.
			let noImplicitFloatOps = dag.mMF.mSource.HasFnAttribute(.NoImplicitFloat);
			if (IsTypeLegal(MVT.v2i64) && !noImplicitFloatOps)
			{
				var wide = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v2i64, n[0]);
				wide = dag.GetNode(ISD.CTPOP, loc, MVT.v2i64, wide);
				// Bit count should fit in 32-bits, extract it as that and then zero
				// extend to i64. Otherwise we end up extracting bits 63:32 separately.
				wide = dag.GetNode(ISD.BITCAST, loc, MVT.v4i32, wide);
				wide = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, MVT.i32, wide, dag.GetVectorIdxConstant(0, loc));
				wide = dag.GetNode(ISD.ZERO_EXTEND, loc, MVT.i64, wide);
				results.Add(wide);
			}
			return;
		case ISD.CTLZ, ISD.CTTZ, ISD.CTLZ_ZERO_UNDEF, ISD.CTTZ_ZERO_UNDEF:
			// Fold i256/i512 CTLZ/CTTZ patterns to make use of AVX512
			// vXi64 CTLZ/CTTZ and VECTOR_COMPRESS.
			// Compute the CTLZ/CTTZ of each element, add the element's bit offset,
			// compress the result to remove all zero elements (passthru is set to
			// scalar bitwidth if all elements are zero) and extract the lowest
			// compressed element.
			let n0 = n[0];
			let type = n.GetType(0);
			if ((type == MVT.i256) && !MayFoldIntoVector(n0, mSubtarget))
				return;
			int sizeInBits = type.Bits;
			let vecVT = MVT.Vector(MVT.i64, sizeInBits / 64);
			let boolVT = MVT.Vector(MVT.i1, vecVT.Count);
			var vec = dag.GetBitcast(vecVT, n0);
			let revMask = scope List<int32>();
			let offsets = scope List<SDValue>();
			let e = vecVT.Count;
			for (int i = 0; i != e; ++i)
			{
				revMask.Add((.)((e - 1) - i));
				offsets.Add(dag.GetConstant((uint64)(i * 64), loc, MVT.i64));
			}
			// CTLZ - reverse the elements as we want the top non-zero element at the
			// bottom for compression.
			int32 vecOpc = ISD.CTTZ;
			if ((opc == ISD.CTLZ) || (opc == ISD.CTLZ_ZERO_UNDEF))
			{
				vecOpc = ISD.CTLZ;
				vec = dag.GetVectorShuffle(vecVT, loc, vec, vec, revMask);
			}
			var passThrough = dag.GetUndef(vecVT);
			if ((opc == ISD.CTLZ) || (opc == ISD.CTTZ))
				passThrough = dag.GetConstant((uint64)sizeInBits, loc, vecVT);
			let isNonZero = dag.GetSetCC(loc, boolVT, vec, dag.GetConstant(0, loc, vecVT), CondCode.SETNE);
			var cnt = dag.GetNode(vecOpc, loc, vecVT, vec);
			cnt = dag.GetNode(ISD.ADD, loc, vecVT, cnt, dag.GetBuildVector(vecVT, loc, offsets));
			cnt = dag.GetNode(ISD.VECTOR_COMPRESS, loc, vecVT, cnt, isNonZero, passThrough);
			cnt = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, MVT.i64, cnt, dag.GetVectorIdxConstant(0, loc));
			results.Add(dag.GetZExtOrTrunc(cnt, loc, type));
			return;
		case ISD.MUL:
			let type = n.GetType(0);
			// Pre-promote these to vXi16 to avoid op legalization thinking all 16
			// elements are needed.
			let mulVT = MVT.Vector(MVT.i16, type.Count);
			let op0 = dag.GetNode(ISD.ANY_EXTEND, loc, mulVT, n[0]);
			let op1 = dag.GetNode(ISD.ANY_EXTEND, loc, mulVT, n[1]);
			var res = dag.GetNode(ISD.MUL, loc, mulVT, op0, op1);
			res = dag.GetNode(ISD.TRUNCATE, loc, type, res);
			int numConcats = 16 / type.Count;
			let concatOps = scope List<SDValue>()..Resize(numConcats, dag.GetUndef(type));
			concatOps[0] = res;
			res = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v16i8, concatOps);
			results.Add(res);
			return;
		case ISD.SMULO, ISD.UMULO:
			let type = n.GetType(0);
			let isSigned = opc == ISD.SMULO;
			int32 extOpc = isSigned ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND;
			let op0 = dag.GetNode(extOpc, loc, MVT.v2i64, n[0]);
			let op1 = dag.GetNode(extOpc, loc, MVT.v2i64, n[1]);
			var res = dag.GetNode(ISD.MUL, loc, MVT.v2i64, op0, op1);
			// Extract the high 32 bits from each result using PSHUFD.
			// TODO: Could use SRL+TRUNCATE but that doesn't become a PSHUFD.
			var hi = dag.GetBitcast(MVT.v4i32, res);
			hi = dag.GetVectorShuffle(MVT.v4i32, loc, hi, hi, int32[?](1, 3, -1, -1));
			hi = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, hi, dag.GetVectorIdxConstant(0, loc));
			// Truncate the low bits of the result. This will become PSHUFD.
			res = dag.GetNode(ISD.TRUNCATE, loc, type, res);
			SDValue hiCmp = default;
			if (isSigned)
			{
				// SMULO overflows if the high bits don't match the sign of the low.
				hiCmp = dag.GetNode(ISD.SRA, loc, type, res, dag.GetConstant(31, loc, type));
			}
			else
			{
				// UMULO overflows if the high bits are non-zero.
				hiCmp = dag.GetConstant(0, loc, type);
			}
			let ovf = dag.GetSetCC(loc, n.GetType(1), hi, hiCmp, CondCode.SETNE);
			// Widen the result with by padding with undef.
			res = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v4i32, res, dag.GetUndef(type));
			results.Add(res);
			results.Add(ovf);
			return;
		case X86ISD.VPMADDWD:
			// Legalize types for X86ISD::VPMADDWD by widening.
			let type = n.GetType(0);
			let inVT = n[0].Type;
			int numConcat = 128 / inVT.Bits;
			let inWideVT = EVT.Vector(inVT.Scalar, numConcat * inVT.Count);
			let wideVT = EVT.Vector(type.Scalar, numConcat * type.Count);
			let ops = scope List<SDValue>()..Resize(numConcat, dag.GetUndef(inVT));
			ops[0] = n[0];
			let inVec0 = dag.GetNode(ISD.CONCAT_VECTORS, loc, inWideVT, ops);
			ops[0] = n[1];
			let inVec1 = dag.GetNode(ISD.CONCAT_VECTORS, loc, inWideVT, ops);
			let res = dag.GetNode(opc, loc, wideVT, inVec0, inVec1);
			results.Add(res);
			return;
		// We might have generated v2f32 FMIN/FMAX operations. Widen them to v4f32.
		case X86ISD.FMINC, X86ISD.FMIN, X86ISD.FMAXC, X86ISD.FMAX, X86ISD.STRICT_FMIN, X86ISD.STRICT_FMAX:
			let type = n.GetType(0);
			let isStrict = (opc == X86ISD.STRICT_FMIN) || (opc == X86ISD.STRICT_FMAX);
			let undef = dag.GetUndef(type);
			let lhs = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v4f32, n[isStrict ? 1 : 0], undef);
			let rhs = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v4f32, n[isStrict ? 2 : 1], undef);
			SDValue res = default;
			if (isStrict)
				res = dag.GetNode(opc, loc, EVT[?](MVT.v4f32, MVT.Other), SDValue[?](n[0], lhs, rhs));
			else
				res = dag.GetNode(opc, loc, MVT.v4f32, lhs, rhs);
			results.Add(res);
			if (isStrict)
				results.Add(res.GetValue(1));
			return;
		case ISD.SDIV, ISD.UDIV, ISD.SREM, ISD.UREM:
			let type = n.GetType(0);
			if (type.IsVector)
			{
				// If this RHS is a constant splat vector we can widen this and let
				// division/remainder by constant optimize it.
				// TODO: Can we do something for non-splat?
				APInt splatVal = default;
				if (SDPattern.IsConstantSplatVector(n[1].mNode, out splatVal))
				{
					int numConcats = 128 / type.Bits;
					let ops0 = scope List<SDValue>()..Resize(numConcats, dag.GetUndef(type));
					ops0[0] = n[0];
					let resVT = GetTypeToTransformTo(type);
					let n0 = dag.GetNode(ISD.CONCAT_VECTORS, loc, resVT, ops0);
					let n1 = dag.GetConstant(splatVal, loc, resVT);
					let res = dag.GetNode(opc, loc, resVT, n0, n1);
					results.Add(res);
				}
				return;
			}
			results.Add(LowerWin64I128OP(SDValue(n, 0), dag));
			return;
		case ISD.TRUNCATE:
			let type = n.GetSimpleType(0);
			if (GetTypeAction(type) != LegalizeTypeAction.WidenVector)
				return;
			// The generic legalizer will try to widen the input type to the same
			// number of elements as the widened result type. But this isn't always
			// the best thing so do some custom legalization to avoid some cases.
			let widenVT = GetTypeToTransformTo(type).Simple;
			var inValue = n[0];
			let inVT = inValue.Type;
			let inEltVT = inVT.Scalar;
			let eltVT = type.Scalar;
			let minElts = type.Count;
			let widenNumElts = widenVT.Count;
			int inBits = inVT.Bits;
			// See if there are sufficient leading bits to perform a PACKUS/PACKSS.
			int32 packOpcode = 0;
			let src = MatchTruncateWithPACK(ref packOpcode, type, inValue, loc, dag, mSubtarget, n.mFlags);
			if (src.IsValid)
			{
				var res = TruncateVectorWithPACK(packOpcode, type, src, loc, dag, mSubtarget);
				if (res.IsValid)
				{
					res = WidenSubVector(widenVT, res, false, mSubtarget, dag, loc);
					results.Add(res);
					return;
				}
			}
			if (((128 % inBits) == 0) && widenVT.Is128BitVector)
			{
				// 128 bit and smaller inputs should avoid truncate all together and
				// use a shuffle.
				if ((inEltVT.Bits % eltVT.Bits) == 0)
				{
					int scale = inEltVT.Bits / eltVT.Bits;
					let truncMask = scope List<int32>()..Resize(widenNumElts, -1);
					for (int i = 0; i < minElts; ++i)
						truncMask[i] = (.)(scale * i);
					var widenIn = WidenSubVector(inValue, false, mSubtarget, dag, loc, 128);
					widenIn = dag.GetBitcast(widenVT, widenIn);
					results.Add(dag.GetVectorShuffle(widenVT, loc, widenIn, widenIn, truncMask));
					return;
				}
			}
			// With AVX512 there are some cases that can use a target specific
			// truncate node to go from 256/512 to less than 128 with zeros in the
			// upper elements of the 128 bit result.
			if (mSubtarget.HasAVX512 && IsTypeLegal(inVT))
			{
				// We can use VTRUNC directly if for 256 bits with VLX or for any 512.
				if (((inBits == 256) && mSubtarget.HasVLX) || (inBits == 512))
				{
					results.Add(dag.GetNode(X86ISD.VTRUNC, loc, widenVT, inValue));
					return;
				}
				// There's one case we can widen to 512 bits and use VTRUNC.
				if ((inVT == MVT.v4i64) && (type == MVT.v4i8) && IsTypeLegal(MVT.v8i64))
				{
					inValue = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v8i64, inValue, dag.GetUndef(MVT.v4i64));
					results.Add(dag.GetNode(X86ISD.VTRUNC, loc, widenVT, inValue));
					return;
				}
			}
			if (mSubtarget.HasVLX && (inVT == MVT.v8i64) && (type == MVT.v8i8) && (GetTypeAction(inVT) == LegalizeTypeAction.SplitVector) && IsTypeLegal(MVT.v4i64))
			{
				// Input needs to be split and output needs to widened. Let's use two
				// VTRUNCs, and shuffle their results together into the wider type.
				SDValue lo = default;
				SDValue hi = default;
				(lo, hi) = dag.SplitVector(inValue, loc);
				lo = dag.GetNode(X86ISD.VTRUNC, loc, MVT.v16i8, lo);
				hi = dag.GetNode(X86ISD.VTRUNC, loc, MVT.v16i8, hi);
				let res = dag.GetVectorShuffle(MVT.v16i8, loc, lo, hi, int32[?](0, 1, 2, 3, 16, 17, 18, 19, -1, -1, -1, -1, -1, -1, -1, -1));
				results.Add(res);
				return;
			}
			// Attempt to widen the truncation input vector to let LowerTRUNCATE handle
			// this via type legalization.
			if (((inEltVT == MVT.i16) || (inEltVT == MVT.i32) || (inEltVT == MVT.i64)) && ((eltVT == MVT.i8) || (eltVT == MVT.i16) || (eltVT == MVT.i32)) &&
				(!mSubtarget.HasSSSE3 || (!IsTypeLegal(inVT) && !((minElts <= 4) && (inEltVT == MVT.i64) && (eltVT == MVT.i8)))))
			{
				let widenIn = WidenSubVector(inValue, false, mSubtarget, dag, loc, inEltVT.Bits * widenNumElts);
				results.Add(dag.GetNode(ISD.TRUNCATE, loc, widenVT, widenIn));
				return;
			}
			return;
		case ISD.ANY_EXTEND:
			return;
		case ISD.SIGN_EXTEND, ISD.ZERO_EXTEND:
			let type = n.GetType(0);
			var inValue = n[0];
			var inVT = inValue.Type;
			if (!mSubtarget.HasSSE41 && (type == MVT.v4i64) && ((inVT == MVT.v4i16) || (inVT == MVT.v4i8)))
			{
				// Custom split this so we can extend i8/i16->i32 invec. This is better
				// since sign_extend_inreg i8/i16->i64 requires an extend to i32 using
				// sra. Then extending from i32 to i64 using pcmpgt. By custom splitting
				// we allow the sra from the extend to i32 to be shared by the split.
				inValue = dag.GetNode(ISD.SIGN_EXTEND, loc, MVT.v4i32, inValue);
				// Fill a vector with sign bits for each element.
				let zero = dag.GetConstant(0, loc, MVT.v4i32);
				let signBits = dag.GetSetCC(loc, MVT.v4i32, zero, inValue, CondCode.SETGT);
				// Create an unpackl and unpackh to interleave the sign bits then bitcast
				// to v2i64.
				var lo = dag.GetVectorShuffle(MVT.v4i32, loc, inValue, signBits, int32[?](0, 4, 1, 5));
				lo = dag.GetNode(ISD.BITCAST, loc, MVT.v2i64, lo);
				var hi = dag.GetVectorShuffle(MVT.v4i32, loc, inValue, signBits, int32[?](2, 6, 3, 7));
				hi = dag.GetNode(ISD.BITCAST, loc, MVT.v2i64, hi);
				let res = dag.GetNode(ISD.CONCAT_VECTORS, loc, type, lo, hi);
				results.Add(res);
				return;
			}
			if ((type == MVT.v16i32) || (type == MVT.v8i64))
			{
				if (!inVT.Is128BitVector)
				{
					// Not a 128 bit vector, but maybe type legalization will promote
					// it to 128 bits.
					if (GetTypeAction(inVT) != LegalizeTypeAction.PromoteInteger)
						return;
					inVT = GetTypeToTransformTo(inVT);
					if (!inVT.Is128BitVector)
						return;
					// Promote the input to 128 bits. Type legalization will turn this into
					// zext_inreg/sext_inreg.
					inValue = dag.GetNode(opc, loc, inVT, inValue);
				}
				// Perform custom splitting instead of the two stage extend we would get
				// by default.
				EVT loVT = default;
				EVT hiVT = default;
				(loVT, hiVT) = dag.GetSplitDestVTs(n.GetType(0));
				let lo = GetEXTENDVECTORINREG(opc, loc, loVT, inValue, dag);
				// We need to shift the input over by half the number of elements.
				let numElts = inVT.Count;
				int halfNumElts = numElts / 2;
				let shufMask = scope List<int32>()..Resize(numElts, cSentinelUndef);
				for (int i = 0; i != halfNumElts; ++i)
					shufMask[i] = (.)(i + halfNumElts);
				var hi = dag.GetVectorShuffle(inVT, loc, inValue, inValue, shufMask);
				hi = GetEXTENDVECTORINREG(opc, loc, hiVT, hi, dag);
				let res = dag.GetNode(ISD.CONCAT_VECTORS, loc, type, lo, hi);
				results.Add(res);
			}
			return;
		case ISD.FP_TO_SINT_SAT, ISD.FP_TO_UINT_SAT:
			if (!mSubtarget.HasAVX10_2)
				return;
			let isSigned = opc == ISD.FP_TO_SINT_SAT;
			let type = n.GetType(0);
			let op = n[0];
			let opVT = op.Type;
			SDValue res = default;
			if ((type == MVT.v2i32) && (opVT == MVT.v2f64))
			{
				if (isSigned)
					res = dag.GetNode(X86ISD.FP_TO_SINT_SAT, loc, MVT.v4i32, op);
				else
					res = dag.GetNode(X86ISD.FP_TO_UINT_SAT, loc, MVT.v4i32, op);
				results.Add(res);
			}
			return;
		case ISD.FP_TO_SINT, ISD.STRICT_FP_TO_SINT, ISD.FP_TO_UINT, ISD.STRICT_FP_TO_UINT:
			let isStrict = n.IsStrictFPOpcode;
			let isSigned = (opc == ISD.FP_TO_SINT) || (opc == ISD.STRICT_FP_TO_SINT);
			let type = n.GetType(0);
			var src = n[isStrict ? 1 : 0];
			var chain = isStrict ? n[0] : SDValue();
			let srcVT = src.Type;
			SDValue res = default;
			if (IsSoftF16(srcVT, mSubtarget))
			{
				let nvt = type.ChangeElementType(MVT.f32);
				if (isStrict)
				{
					res = dag.GetNode(opc, loc, EVT[?](type, MVT.Other), SDValue[?](chain, dag.GetNode(ISD.STRICT_FP_EXTEND, loc, EVT[?](nvt, MVT.Other), SDValue[?](chain,
						src))));
					chain = res.GetValue(1);
				}
				else
					res = dag.GetNode(opc, loc, type, dag.GetNode(ISD.FP_EXTEND, loc, nvt, src));
				results.Add(res);
				if (isStrict)
					results.Add(chain);
				return;
			}
			if (type.IsVector && mSubtarget.HasFP16 && mSubtarget.HasVLX && (srcVT.Scalar == MVT.f16))
			{
				let eleVT = type.Scalar;
				let resVT = (eleVT == MVT.i32) ? MVT.v4i32 : MVT.v8i16;
				if (srcVT != MVT.v8f16)
				{
					let tmp = isStrict ? dag.GetConstantFP(0.0, loc, srcVT) : dag.GetUndef(srcVT);
					let ops = scope List<SDValue>()..Resize((srcVT == MVT.v2f16) ? 4 : 2, tmp);
					ops[0] = src;
					src = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v8f16, ops);
				}
				if (isStrict)
				{
					opc = isSigned ? X86ISD.STRICT_CVTTP2SI : X86ISD.STRICT_CVTTP2UI;
					res = dag.GetNode(opc, loc, EVT[?](resVT, MVT.Other), SDValue[?](n[0], src));
					chain = res.GetValue(1);
				}
				else
				{
					opc = isSigned ? X86ISD.CVTTP2SI : X86ISD.CVTTP2UI;
					res = dag.GetNode(opc, loc, resVT, src);
				}
				// TODO: Need to add exception check code for strict FP.
				if (eleVT.Bits < 16)
				{
					let tmpVT = MVT.Vector(eleVT.Simple, 8);
					res = dag.GetNode(ISD.TRUNCATE, loc, tmpVT, res);
					// Now widen to 128 bits.
					int numConcats = 128 / tmpVT.Bits;
					let concatVT = MVT.Vector(eleVT.Simple, 8 * numConcats);
					let concatOps = scope List<SDValue>()..Resize(numConcats, dag.GetUndef(tmpVT));
					concatOps[0] = res;
					res = dag.GetNode(ISD.CONCAT_VECTORS, loc, concatVT, concatOps);
				}
				results.Add(res);
				if (isStrict)
					results.Add(chain);
				return;
			}
			if (type.IsVector && (type.ScalarBits < 32))
			{
				// Try to create a 128 bit vector, but don't exceed a 32 bit element.
				let newEltWidth = Math.Min(128 / type.Count, 32);
				let promoteVT = MVT.Vector(MVT.Integer(newEltWidth), type.Count);
				SDValue res = default;
				SDValue chain = default;
				if (isStrict)
				{
					res = dag.GetNode(ISD.STRICT_FP_TO_SINT, loc, EVT[?](promoteVT, MVT.Other), SDValue[?](n[0], src));
					chain = res.GetValue(1);
				}
				else
					res = dag.GetNode(ISD.FP_TO_SINT, loc, promoteVT, src);
				// Preserve what we know about the size of the original result. If the
				// result is v2i32, we have to manually widen the assert.
				if (promoteVT == MVT.v2i32)
					res = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v4i32, res, dag.GetUndef(MVT.v2i32));
				res = dag.GetNode(!isSigned ? ISD.AssertZext : ISD.AssertSext, loc, res.Type, res, dag.GetValueType(type.Scalar));
				if (promoteVT == MVT.v2i32)
					res = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, MVT.v2i32, res, dag.GetVectorIdxConstant(0, loc));
				// Truncate back to the original width.
				res = dag.GetNode(ISD.TRUNCATE, loc, type, res);
				// Now widen to 128 bits.
				int numConcats = 128 / type.Bits;
				let concatVT = MVT.Vector(type.Simple.Scalar, type.Count * numConcats);
				let concatOps = scope List<SDValue>()..Resize(numConcats, dag.GetUndef(type));
				concatOps[0] = res;
				res = dag.GetNode(ISD.CONCAT_VECTORS, loc, concatVT, concatOps);
				results.Add(res);
				if (isStrict)
					results.Add(chain);
				return;
			}
			if (type == MVT.v2i32)
			{
				if (src.Type == MVT.v2f64)
				{
					if (!isSigned && !mSubtarget.HasAVX512)
					{
						let res = ExpandFPTOUINTSSE(MVT.v4i32, src, loc, dag, mSubtarget);
						results.Add(res);
						return;
					}
					if (isStrict)
						opc = isSigned ? X86ISD.STRICT_CVTTP2SI : X86ISD.STRICT_CVTTP2UI;
					else
						opc = isSigned ? X86ISD.CVTTP2SI : X86ISD.CVTTP2UI;
					// If we have VLX we can emit a target specific FP_TO_UINT node,.
					if (!isSigned && !mSubtarget.HasVLX)
					{
						// Otherwise we can defer to the generic legalizer which will widen
						// the input as well. This will be further widened during op
						// legalization to v8i32<-v8f64.
						// For strict nodes we'll need to widen ourselves.
						// FIXME: Fix the type legalizer to safely widen strict nodes?
						if (!isStrict)
							return;
						src = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v4f64, src, dag.GetConstantFP(0.0, loc, MVT.v2f64));
						opc = n.mOpcode;
					}
					SDValue res = default;
					SDValue chain = default;
					if (isStrict)
					{
						res = dag.GetNode(opc, loc, EVT[?](MVT.v4i32, MVT.Other), SDValue[?](n[0], src));
						chain = res.GetValue(1);
					}
					else
						res = dag.GetNode(opc, loc, MVT.v4i32, src);
					results.Add(res);
					if (isStrict)
						results.Add(chain);
					return;
				}
				// Custom widen strict v2f32->v2i32 by padding with zeros.
				// FIXME: Should generic type legalizer do this?
				if ((src.Type == MVT.v2f32) && isStrict)
				{
					src = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v4f32, src, dag.GetConstantFP(0.0, loc, MVT.v2f32));
					let res = dag.GetNode(opc, loc, EVT[?](MVT.v4i32, MVT.Other), SDValue[?](n[0], src));
					results.Add(res);
					results.Add(res.GetValue(1));
					return;
				}
				// The FP_TO_INTHelper below only handles f32/f64/f80 scalar inputs,
				// so early out here.
				return;
			}
			if ((mSubtarget.HasDQI && (type == MVT.i64) && ((srcVT == MVT.f32) || (srcVT == MVT.f64))) || (mSubtarget.HasFP16 && (srcVT == MVT.f16)))
			{
				int numElts = mSubtarget.HasVLX ? 2 : 8;
				// If we use a 128-bit result we might need to use a target specific node.
				let srcElts = Math.Max(numElts, 128 / srcVT.Bits);
				let vecVT = MVT.Vector(MVT.i64, numElts);
				let vecInVT = MVT.Vector(srcVT.Simple, srcElts);
				if (numElts != srcElts)
				{
					if (isStrict)
						opc = isSigned ? X86ISD.STRICT_CVTTP2SI : X86ISD.STRICT_CVTTP2UI;
					else
						opc = isSigned ? X86ISD.CVTTP2SI : X86ISD.CVTTP2UI;
				}
				let zeroIdx = dag.GetVectorIdxConstant(0, loc);
				var res = dag.GetNode(ISD.INSERT_VECTOR_ELT, loc, vecInVT, dag.GetConstantFP(0.0, loc, vecInVT), src, zeroIdx);
				SDValue chain = default;
				if (isStrict)
				{
					let tys = dag.GetVTList(vecVT, MVT.Other);
					res = dag.GetNode(opc, n, tys, n[0], res);
					chain = res.GetValue(1);
				}
				else
					res = dag.GetNode(opc, n, vecVT, res);
				res = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, res, zeroIdx);
				results.Add(res);
				if (isStrict)
					results.Add(chain);
				return;
			}
			if ((type == MVT.i128) && mSubtarget.IsTargetWin64)
			{
				let converted = LowerWin64FPToInt128(SDValue(n, 0), dag, ref chain);
				results.Add(converted);
				if (isStrict)
					results.Add(chain);
				return;
			}
			let v = FPTOINTHelper(SDValue(n, 0), dag, isSigned, ref chain);
			if (v.IsValid)
			{
				results.Add(v);
				if (isStrict)
					results.Add(chain);
			}
			return;
		case ISD.LRINT:
			if (n.GetType(0) == MVT.v2i32)
			{
				var src = n[0];
				if (mSubtarget.HasFP16 && (src.Type == MVT.v2f16))
				{
					src = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v4f16, src, dag.GetUndef(MVT.v2f16));
					src = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v8f16, src, dag.GetUndef(MVT.v4f16));
				}
				else if (src.Type != MVT.v2f64)
					return;
				results.Add(dag.GetNode(X86ISD.CVTP2SI, loc, MVT.v4i32, src));
				return;
			}
			fallthrough;
		case ISD.LLRINT:
			let v = LRINTLLRINTHelper(n, dag);
			if (v.IsValid)
				results.Add(v);
			return;
		case ISD.SINT_TO_FP, ISD.STRICT_SINT_TO_FP, ISD.UINT_TO_FP, ISD.STRICT_UINT_TO_FP:
			let isStrict = n.IsStrictFPOpcode;
			let isSigned = (opc == ISD.SINT_TO_FP) || (opc == ISD.STRICT_SINT_TO_FP);
			let type = n.GetType(0);
			var src = n[isStrict ? 1 : 0];
			if ((type.Scalar == MVT.f16) && mSubtarget.HasFP16 && mSubtarget.HasVLX)
			{
				if (src.Type.Scalar == MVT.i16)
					return;
				if ((type == MVT.v2f16) && (src.Type == MVT.v2i32))
					src = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v4i32, src, isStrict ? dag.GetConstant(0, loc, MVT.v2i32) : dag.GetUndef(MVT.v2i32));
				if (isStrict)
				{
					int32 opc = isSigned ? X86ISD.STRICT_CVTSI2P : X86ISD.STRICT_CVTUI2P;
					let res = dag.GetNode(opc, loc, EVT[?](MVT.v8f16, MVT.Other), SDValue[?](n[0], src));
					results.Add(res);
					results.Add(res.GetValue(1));
				}
				else
				{
					int32 opc = isSigned ? X86ISD.CVTSI2P : X86ISD.CVTUI2P;
					results.Add(dag.GetNode(opc, loc, MVT.v8f16, src));
				}
				return;
			}
			if (type != MVT.v2f32)
				return;
			let srcVT = src.Type;
			if (mSubtarget.HasDQI && mSubtarget.HasVLX && (srcVT == MVT.v2i64))
			{
				if (isStrict)
				{
					int32 opc = isSigned ? X86ISD.STRICT_CVTSI2P : X86ISD.STRICT_CVTUI2P;
					let res = dag.GetNode(opc, loc, EVT[?](MVT.v4f32, MVT.Other), SDValue[?](n[0], src));
					results.Add(res);
					results.Add(res.GetValue(1));
				}
				else
				{
					int32 opc = isSigned ? X86ISD.CVTSI2P : X86ISD.CVTUI2P;
					results.Add(dag.GetNode(opc, loc, MVT.v4f32, src));
				}
				return;
			}
			if ((srcVT == MVT.v2i64) && !isSigned && mSubtarget.Is64Bit && mSubtarget.HasSSE41 && !mSubtarget.HasAVX512)
			{
				let zero = dag.GetConstant(0, loc, srcVT);
				let one = dag.GetConstant(1, loc, srcVT);
				let sign = dag.GetNode(ISD.OR, loc, srcVT, dag.GetNode(ISD.SRL, loc, srcVT, src, one), dag.GetNode(ISD.AND, loc, srcVT, src, one));
				var isNeg = dag.GetSetCC(loc, MVT.v2i64, src, zero, CondCode.SETLT);
				let signSrc = dag.GetSelect(loc, srcVT, isNeg, sign, src);
				let signCvts = scope List<SDValue>()..Resize(4, dag.GetConstantFP(0.0, loc, MVT.f32));
				for (int i = 0; i != 2; ++i)
				{
					let elt = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, MVT.i64, signSrc, dag.GetVectorIdxConstant((uint64)i, loc));
					if (isStrict)
						signCvts[i] = dag.GetNode(ISD.STRICT_SINT_TO_FP, loc, EVT[?](MVT.f32, MVT.Other), SDValue[?](n[0], elt));
					else
						signCvts[i] = dag.GetNode(ISD.SINT_TO_FP, loc, MVT.f32, elt);
				}
				let signCvt = dag.GetBuildVector(MVT.v4f32, loc, signCvts);
				SDValue slow = default;
				SDValue chain = default;
				if (isStrict)
				{
					chain = dag.GetNode(ISD.TokenFactor, loc, MVT.Other, signCvts[0].GetValue(1), signCvts[1].GetValue(1));
					slow = dag.GetNode(ISD.STRICT_FADD, loc, EVT[?](MVT.v4f32, MVT.Other), SDValue[?](chain, signCvt, signCvt));
					chain = slow.GetValue(1);
				}
				else
					slow = dag.GetNode(ISD.FADD, loc, MVT.v4f32, signCvt, signCvt);
				isNeg = dag.GetBitcast(MVT.v4i32, isNeg);
				isNeg = dag.GetVectorShuffle(MVT.v4i32, loc, isNeg, isNeg, int32[?](1, 3, -1, -1));
				let cvt = dag.GetSelect(loc, MVT.v4f32, isNeg, slow, signCvt);
				results.Add(cvt);
				if (isStrict)
					results.Add(chain);
				return;
			}
			if (srcVT != MVT.v2i32)
				return;
			if (isSigned || mSubtarget.HasAVX512)
			{
				if (!isStrict)
					return;
				// Custom widen strict v2i32->v2f32 to avoid scalarization.
				// FIXME: Should generic type legalizer do this?
				src = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v4i32, src, dag.GetConstant(0, loc, MVT.v2i32));
				let res = dag.GetNode(opc, loc, EVT[?](MVT.v4f32, MVT.Other), SDValue[?](n[0], src));
				results.Add(res);
				results.Add(res.GetValue(1));
				return;
			}
			let zExtIn = dag.GetNode(ISD.ZERO_EXTEND, loc, MVT.v2i64, src);
			let vBias = dag.GetConstantFP(APFloat(FloatKind.Double, APInt(64, 0x4330000000000000)), loc, MVT.v2f64);
			var or = dag.GetNode(ISD.OR, loc, MVT.v2i64, zExtIn, dag.GetBitcast(MVT.v2i64, vBias));
			or = dag.GetBitcast(MVT.v2f64, or);
			if (isStrict)
			{
				let sub = dag.GetNode(ISD.STRICT_FSUB, loc, EVT[?](MVT.v2f64, MVT.Other), SDValue[?](n[0], or, vBias));
				let res = dag.GetNode(X86ISD.STRICT_VFPROUND, loc, EVT[?](MVT.v4f32, MVT.Other), SDValue[?](sub.GetValue(1), sub));
				results.Add(res);
				results.Add(res.GetValue(1));
			}
			else
			{
				// TODO: Are there any fast-math-flags to propagate here?
				let sub = dag.GetNode(ISD.FSUB, loc, MVT.v2f64, or, vBias);
				results.Add(dag.GetNode(X86ISD.VFPROUND, loc, MVT.v4f32, sub));
			}
			return;
		case ISD.STRICT_FP_ROUND, ISD.FP_ROUND:
			let isStrict = n.IsStrictFPOpcode;
			let chain = isStrict ? n[0] : SDValue();
			var src = n[isStrict ? 1 : 0];
			let rnd = n[isStrict ? 2 : 1];
			let srcVT = src.Type;
			let type = n.GetType(0);
			SDValue v = default;
			if ((type == MVT.v2f16) && (src.Type == MVT.v2f32))
			{
				let ext = isStrict ? dag.GetConstantFP(0.0, loc, MVT.v2f32) : dag.GetUndef(MVT.v2f32);
				src = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v4f32, src, ext);
			}
			if (!mSubtarget.HasFP16 && (type.Scalar == MVT.f16))
			{
				if (srcVT.Scalar != MVT.f32)
					return;
				if (isStrict)
					v = dag.GetNode(X86ISD.STRICT_CVTPS2PH, loc, EVT[?](MVT.v8i16, MVT.Other), SDValue[?](chain, src, rnd));
				else
					v = dag.GetNode(X86ISD.CVTPS2PH, loc, MVT.v8i16, src, rnd);
				results.Add(dag.GetBitcast(MVT.v8f16, v));
				if (isStrict)
					results.Add(v.GetValue(1));
				return;
			}
			if (!IsTypeLegal(src.Type))
				return;
			let newVT = (type.Scalar == MVT.f16) ? MVT.v8f16 : MVT.v4f32;
			if (isStrict)
				v = dag.GetNode(X86ISD.STRICT_VFPROUND, loc, EVT[?](newVT, MVT.Other), SDValue[?](chain, src));
			else
				v = dag.GetNode(X86ISD.VFPROUND, loc, newVT, src);
			results.Add(v);
			if (isStrict)
				results.Add(v.GetValue(1));
			return;
		case ISD.FP_EXTEND, ISD.STRICT_FP_EXTEND:
			// Right now, only MVT::v2f32 has OperationAction for FP_EXTEND.
			// No other ValueType for FP_EXTEND should reach this point.
			if (!mSubtarget.HasFP16 || !mSubtarget.HasVLX)
				return;
			let isStrict = n.IsStrictFPOpcode;
			let src = n[isStrict ? 1 : 0];
			if (src.Type.Scalar != MVT.f16)
				return;
			let ext = isStrict ? dag.GetConstantFP(0.0, loc, MVT.v2f16) : dag.GetUndef(MVT.v2f16);
			var v = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v4f16, src, ext);
			if (isStrict)
				v = dag.GetNode(ISD.STRICT_FP_EXTEND, loc, EVT[?](MVT.v4f32, MVT.Other), SDValue[?](n[0], v));
			else
				v = dag.GetNode(ISD.FP_EXTEND, loc, MVT.v4f32, v);
			results.Add(v);
			if (isStrict)
				results.Add(v.GetValue(1));
			return;
		case ISD.INTRINSIC_W_CHAIN:
			let intNo = IntrinsicName(n, 1);
			switch (intNo)
			{
			case "llvm.x86.rdtsc":
				return GetReadTimeStampCounter(n, loc, X86.RDTSC, dag, mSubtarget, results);
			case "llvm.x86.rdtscp":
				return GetReadTimeStampCounter(n, loc, X86.RDTSCP, dag, mSubtarget, results);
			case "llvm.x86.rdpmc":
				ExpandIntrinsicWChainHelper(n, loc, dag, X86.RDPMC, X86.ECX, mSubtarget, results);
				return;
			case "llvm.x86.rdpru":
				ExpandIntrinsicWChainHelper(n, loc, dag, X86.RDPRU, X86.ECX, mSubtarget, results);
				return;
			case "llvm.x86.xgetbv":
				ExpandIntrinsicWChainHelper(n, loc, dag, X86.XGETBV, X86.ECX, mSubtarget, results);
				return;
			default:
				CodeGenError.Fatal("Do not know how to custom type legalize this intrinsic operation!");
			}
		case ISD.READCYCLECOUNTER:
			return GetReadTimeStampCounter(n, loc, X86.RDTSC, dag, mSubtarget, results);
		case ISD.ATOMIC_CMP_SWAP_WITH_SUCCESS:
			let t = n.GetType(0);
			let regs64bit = t == MVT.i128;
			let halfT = regs64bit ? MVT.i64 : MVT.i32;
			SDValue cpInL = default;
			SDValue cpInH = default;
			(cpInL, cpInH) = dag.SplitScalar(n[2], loc, halfT, halfT);
			cpInL = dag.GetCopyToReg(n[0], loc, Register(regs64bit ? X86.RAX : X86.EAX), cpInL, SDValue());
			cpInH = dag.GetCopyToReg(cpInL.GetValue(0), loc, Register(regs64bit ? X86.RDX : X86.EDX), cpInH, cpInL.GetValue(1));
			SDValue swapInL = default;
			SDValue swapInH = default;
			(swapInL, swapInH) = dag.SplitScalar(n[3], loc, halfT, halfT);
			swapInH = dag.GetCopyToReg(cpInH.GetValue(0), loc, Register(regs64bit ? X86.RCX : X86.ECX), swapInH, cpInH.GetValue(1));
			// In 64-bit mode we might need the base pointer in RBX, but we can't know
			// until later. So we keep the RBX input in a vreg and use a custom
			// inserter.
			// Since RBX will be a reserved register the register allocator will not
			// make sure its value will be properly saved and restored around this
			// live-range.
			SDValue result = default;
			let tys = dag.GetVTList(MVT.Other, MVT.Glue);
			let mmo = ((AtomicSDNode)n).mMMO;
			if (regs64bit)
			{
				SDValue[?] ops = .(swapInH.GetValue(0), n[1], swapInL, swapInH.GetValue(1));
				result = dag.GetMemIntrinsicNode(X86ISD.LCMPXCHG16_DAG, loc, tys, ops, t, mmo);
			}
			else
			{
				swapInL = dag.GetCopyToReg(swapInH.GetValue(0), loc, Register(X86.EBX), swapInL, swapInH.GetValue(1));
				SDValue[?] ops = .(swapInL.GetValue(0), n[1], swapInL.GetValue(1));
				result = dag.GetMemIntrinsicNode(X86ISD.LCMPXCHG8_DAG, loc, tys, ops, t, mmo);
			}
			let cpOutL = dag.GetCopyFromReg(result.GetValue(0), loc, Register(regs64bit ? X86.RAX : X86.EAX), halfT, result.GetValue(1));
			let cpOutH = dag.GetCopyFromReg(cpOutL.GetValue(1), loc, Register(regs64bit ? X86.RDX : X86.EDX), halfT, cpOutL.GetValue(2));
			SDValue[?] opsF = .(cpOutL.GetValue(0), cpOutH.GetValue(0));
			let eflags = dag.GetCopyFromReg(cpOutH.GetValue(1), loc, Register(X86.EFLAGS), MVT.i32, cpOutH.GetValue(2));
			var success = GetSetCC(X86.COND_E, eflags, loc, dag);
			success = dag.GetZExtOrTrunc(success, loc, n.GetType(1));
			results.Add(dag.GetNode(ISD.BUILD_PAIR, loc, t, opsF));
			results.Add(success);
			results.Add(eflags.GetValue(1));
			return;
		case ISD.ATOMIC_LOAD:
			let noImplicitFloatOps = dag.mMF.mSource.HasFnAttribute(.NoImplicitFloat);
			if (!mSubtarget.UseSoftFloat && !noImplicitFloatOps)
			{
				let node = (AtomicSDNode)n;
				if (n.GetType(0) == MVT.i128)
				{
					if (mSubtarget.Is64Bit && mSubtarget.HasAVX)
					{
						let ld = dag.GetLoad(MVT.v2i64, loc, node.Chain, node.BasePtr, node.mMMO);
						let resL = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, MVT.i64, ld, dag.GetVectorIdxConstant(0, loc));
						let resH = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, MVT.i64, ld, dag.GetVectorIdxConstant(1, loc));
						results.Add(dag.GetNode(ISD.BUILD_PAIR, loc, n.GetType(0), SDValue[?](resL, resH)));
						results.Add(ld.GetValue(1));
						return;
					}
					break;
				}
				if (mSubtarget.HasSSE1)
				{
					// Use a VZEXT_LOAD which will be selected as MOVQ or XORPS+MOVLPS.
					// Then extract the lower 64-bits.
					let ldVT = mSubtarget.HasSSE2 ? MVT.v2i64 : MVT.v4f32;
					let tys = dag.GetVTList(ldVT, MVT.Other);
					SDValue[?] ops = .(node.Chain, node.BasePtr);
					let ld = dag.GetMemIntrinsicNode(X86ISD.VZEXT_LOAD, loc, tys, ops, MVT.i64, node.mMMO);
					if (mSubtarget.HasSSE2)
					{
						let res = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, MVT.i64, ld, dag.GetVectorIdxConstant(0, loc));
						results.Add(res);
						results.Add(ld.GetValue(1));
						return;
					}
					// We use an alternative sequence for SSE1 that extracts as v2f32 and
					// then casts to i64. This avoids a 128-bit stack temporary being
					// created by type legalization if we were to cast v4f32->v2i64.
					var res = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, MVT.v2f32, ld, dag.GetVectorIdxConstant(0, loc));
					res = dag.GetBitcast(MVT.i64, res);
					results.Add(res);
					results.Add(ld.GetValue(1));
					return;
				}
				if (mSubtarget.HasX87)
				{
					// First load this into an 80-bit X87 register. This will put the whole
					// integer into the significand.
					let tys = dag.GetVTList(MVT.f80, MVT.Other);
					SDValue[?] ops = .(node.Chain, node.BasePtr);
					var result = dag.GetMemIntrinsicNode(X86ISD.FILD, loc, tys, ops, MVT.i64, node.mMMO);
					var chain = result.GetValue(1);
					// Now store the X87 register to a stack temporary and convert to i64.
					// This store is not atomic and doesn't need to be.
					// FIXME: We don't need a stack temporary if the result of the load
					// is already being stored. We could just directly store there.
					let stackPtr = dag.CreateStackTemporary(MVT.i64);
					let spfi = ((FrameIndexSDNode)stackPtr.mNode).mIndex;
					let mpi = MachinePointerInfo.FixedStack(dag.mMF, spfi);
					SDValue[?] storeOps = .(chain, result, stackPtr);
					chain = dag.GetMemIntrinsicNode(X86ISD.FIST, loc, dag.GetVTList(MVT.Other), storeOps, MVT.i64, mpi, 0, .Store);
					// Finally load the value back from the stack temporary and return it.
					// This load is not atomic and doesn't need to be.
					// This load will be further type legalized.
					result = dag.GetLoad(MVT.i64, loc, chain, stackPtr, mpi);
					results.Add(result);
					results.Add(result.GetValue(1));
					return;
				}
			}
			// TODO: Use MOVLPS when SSE1 is available?
			// Delegate to generic TypeLegalization. Situations we can really handle
			// should have already been dealt with by AtomicExpandPass.cpp.
		case ISD.ATOMIC_SWAP, ISD.ATOMIC_LOAD_ADD, ISD.ATOMIC_LOAD_SUB, ISD.ATOMIC_LOAD_AND, ISD.ATOMIC_LOAD_OR, ISD.ATOMIC_LOAD_XOR, ISD.ATOMIC_LOAD_NAND,
			ISD.ATOMIC_LOAD_MIN, ISD.ATOMIC_LOAD_MAX, ISD.ATOMIC_LOAD_UMIN, ISD.ATOMIC_LOAD_UMAX:
			break;
		case ISD.BITCAST:
			let dstVT = n.GetType(0);
			let srcVT = n[0].Type;
			// If this is a bitcast from a v64i1 k-register to a i64 on a 32-bit target
			// we can split using the k-register rather than memory.
			if ((srcVT == MVT.v64i1) && (dstVT == MVT.i64) && mSubtarget.HasBWI)
			{
				SDValue lo = default;
				SDValue hi = default;
				(lo, hi) = dag.SplitVectorOperand(n, 0);
				lo = dag.GetBitcast(MVT.i32, lo);
				hi = dag.GetBitcast(MVT.i32, hi);
				let res = dag.GetNode(ISD.BUILD_PAIR, loc, MVT.i64, lo, hi);
				results.Add(res);
				return;
			}
			if (dstVT.IsVector && (srcVT == MVT.x86mmx))
			{
				// FIXME: Use v4f32 for SSE1?
				let wideVT = GetTypeToTransformTo(dstVT);
				var res = dag.GetNode(X86ISD.MOVQ2DQ, loc, MVT.v2i64, n[0]);
				res = dag.GetBitcast(wideVT, res);
				results.Add(res);
				return;
			}
			return;
		case ISD.MGATHER:
			let type = n.GetType(0);
			if (((type == MVT.v2f32) || (type == MVT.v2i32)) && (mSubtarget.HasVLX || !mSubtarget.HasAVX512))
			{
				let gather = (MaskedGatherSDNode)n;
				let index = gather.Index;
				if (index.Type != MVT.v2i64)
					return;
				let wideVT = GetTypeToTransformTo(type);
				var mask = gather.Mask;
				let passThru = dag.GetNode(ISD.CONCAT_VECTORS, loc, wideVT, gather.PassThru, dag.GetUndef(type));
				if (!mSubtarget.HasVLX)
				{
					// We need to widen the mask, but the instruction will only use 2
					// of its elements. So we can use undef.
					mask = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v4i1, mask, dag.GetUndef(MVT.v2i1));
					mask = dag.GetNode(ISD.SIGN_EXTEND, loc, MVT.v4i32, mask);
				}
				SDValue[?] ops = .(gather.Chain, passThru, mask, gather.BasePtr, index, gather.Scale);
				let res = dag.GetMemIntrinsicNode(X86ISD.MGATHER, loc, dag.GetVTList(wideVT, MVT.Other), ops, gather.mMemoryVT, gather.mMMO);
				results.Add(res);
				results.Add(res.GetValue(1));
				return;
			}
			return;
		case ISD.LOAD:
			// Use an f64/i64 load and a scalar_to_vector for v2f32/v2i32 loads. This
			// avoids scalarizing in 32-bit mode. In 64-bit mode this avoids a int->fp
			// cast since type legalization will try to use an i64 load.
			let type = n.GetSimpleType(0);
			if (!SDPattern.IsNonExtLoad(n))
				return;
			let ld = (LoadSDNode)n;
			if (mSubtarget.HasSSE2)
			{
				let ldVT = (mSubtarget.Is64Bit && type.IsInteger) ? MVT.i64 : MVT.f64;
				var res = dag.GetLoad(ldVT, loc, ld.Chain, ld.BasePtr, ld.PointerInfo, ld.BaseAlign, ld.mMMO.mFlags);
				let chain = res.GetValue(1);
				let vecVT = MVT.Vector(ldVT, 2);
				res = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, vecVT, res);
				let wideVT = GetTypeToTransformTo(type);
				res = dag.GetBitcast(wideVT, res);
				results.Add(res);
				results.Add(chain);
				return;
			}
			let tys = dag.GetVTList(MVT.v4f32, MVT.Other);
			SDValue[?] ops = .(ld.Chain, ld.BasePtr);
			let res = dag.GetMemIntrinsicNode(X86ISD.VZEXT_LOAD, loc, tys, ops, MVT.i64, ld.mMMO);
			results.Add(res);
			results.Add(res.GetValue(1));
			return;
		case ISD.ADDRSPACECAST:
			let v = LowerADDRSPACECAST(SDValue(n, 0), dag);
			results.Add(v);
			return;
		case ISD.BITREVERSE:
			// We can use VPPERM/GF2P8AFFINEQB by copying to a vector register and back.
			// We'll need to move the scalar in two i32 pieces.
			results.Add(LowerBITREVERSE(SDValue(n, 0), mSubtarget, dag));
			return;
		case ISD.EXTRACT_VECTOR_ELT:
			// f16 = extract vXf16 %vec, i64 %idx
			let vecOp = n[0];
			let extVT = vecOp.Type.ChangeVectorElementTypeToInteger();
			var split = dag.GetBitcast(extVT, n[0]);
			split = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, MVT.i16, split, n[1]);
			split = dag.GetBitcast(MVT.f16, split);
			results.Add(split);
			return;
		default:
			CodeGenError.Fatal("Do not know how to custom type legalize this operation!");
		}
	}
}
