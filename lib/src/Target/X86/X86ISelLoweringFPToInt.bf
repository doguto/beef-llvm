// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (floating-point to integers)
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
	/// If the given FP_TO_SINT (IsSigned) or FP_TO_UINT (!IsSigned) operation
	/// is legal, or has an fp128 or f16 source (which needs to be promoted to f32),
	/// just return an SDValue().
	/// Otherwise it is assumed to be a conversion from one of f32, f64 or f80
	/// to i16, i32 or i64, and we lower it to a legal sequence and return the
	/// result.
	SDValue FPTOINTHelper(SDValue op, SelectionDAG dag, bool isSigned, ref SDValue chain)
	{
		let isStrict = op.mNode.IsStrictFPOpcode;
		SDLoc loc = op;
		var dstTy = op.Type;
		var value = op[isStrict ? 1 : 0];
		let theVT = value.Type;
		let ptrVT = GetPointerTy(dag.mDataLayout);
		if ((theVT != MVT.f32) && (theVT != MVT.f64) && (theVT != MVT.f80))
		{
			// f16 must be promoted before using the lowering in this routine.
			// fp128 does not use this lowering.
			return default;
		}
		// If using FIST to compute an unsigned i64, we'll need some fixup
		// to handle values above the maximum signed i64.  A FIST is always
		// used for the 32-bit subtarget, but also for f80 on a 64-bit target.
		let unsignedFixup = !isSigned && (dstTy == MVT.i64);
		// FIXME: This does not generate an invalid exception if the input does not
		// fit in i32. PR44019
		if (!isSigned && (dstTy != MVT.i64))
		{
			// Replace the fp-to-uint32 operation with an fp-to-sint64 FIST.
			// The low 32 bits of the fist result will have the correct uint32 result.
			dstTy = MVT.i64;
		}
		// We lower FP->int64 into FISTP64 followed by a load from a temporary
		// stack slot.
		let mf = dag.mMF;
		int memSize = dstTy.StoreSize;
		let ssfi = mf.mFrame.CreateObject(memSize, (uint64)memSize, false);
		let stackSlot = dag.GetFrameIndex(ssfi, ptrVT);
		chain = isStrict ? op[0] : dag.EntryNode;
		SDValue adjust = default;
		// 0x0 or 0x80000000, for result sign bit adjustment.
		if (unsignedFixup)
		{
			// Conversion to unsigned i64 is implemented with a select,
			// depending on whether the source value fits in the range
			// of a signed i64.  Let Thresh be the FP equivalent of
			// 0x8000000000000000ULL.
			//  Adjust = (Value >= Thresh) ? 0x80000000 : 0;
			//  FltOfs = (Value >= Thresh) ? 0x80000000 : 0;
			//  FistSrc = (Value - FltOfs);
			//  Fist-to-mem64 FistSrc
			//  Add 0 or 0x800...0ULL to the 64-bit result, which is equivalent
			//  to XOR'ing the high 32 bits with Adjust.
			// Being a power of 2, Thresh is exactly representable in all FP formats.
			// For X87 we'd like to use the smallest FP type for this constant, but
			// for DAG type consistency we have to match the FP operand type.
			var thresh = APFloat(FloatKind.Single, APInt(32, 0x5f000000));
			if (theVT == MVT.f64)
				thresh = thresh.Convert(FloatKind.Double);
			else if (theVT == MVT.f80)
				thresh = thresh.Convert(FloatKind.X87Extended);
			let threshVal = dag.GetConstantFP(thresh, loc, theVT);
			let resVT = GetSetCCResultType(dag.mDataLayout, theVT);
			SDValue cmp = default;
			if (isStrict)
			{
				cmp = dag.GetSetCC(loc, resVT, value, threshVal, CondCode.SETGE, chain, true);
				chain = cmp.GetValue(1);
			}
			else
				cmp = dag.GetSetCC(loc, resVT, value, threshVal, CondCode.SETGE);
			// Our preferred lowering of
			// (Value >= Thresh) ? 0x8000000000000000ULL : 0
			// is
			// (Value >= Thresh) << 63
			// but since we can get here after LegalOperations, DAGCombine might do the
			// wrong thing if we create a select. So, directly create the preferred
			// version.
			let zext = dag.GetNode(ISD.ZERO_EXTEND, loc, MVT.i64, cmp);
			let const63 = dag.GetConstant(63, loc, MVT.i8);
			adjust = dag.GetNode(ISD.SHL, loc, MVT.i64, zext, const63);
			let fltOfs = dag.GetSelect(loc, theVT, cmp, threshVal, dag.GetConstantFP(0.0, loc, theVT));
			if (isStrict)
			{
				value = dag.GetNode(ISD.STRICT_FSUB, loc, EVT[?](theVT, MVT.Other), SDValue[?](chain, value, fltOfs));
				chain = value.GetValue(1);
			}
			else
				value = dag.GetNode(ISD.FSUB, loc, theVT, value, fltOfs);
		}
		let mpi = MachinePointerInfo.FixedStack(mf, ssfi);
		// FIXME This causes a redundant load/store if the SSE-class value is already
		// in memory, such as if it is on the callstack.
		if (IsScalarFPTypeInSSEReg(theVT))
		{
			chain = dag.GetStore(chain, loc, value, stackSlot, mpi);
			let tys = dag.GetVTList(MVT.f80, MVT.Other);
			SDValue[?] ops = .(chain, stackSlot);
			int fldSize = theVT.StoreSize;
			let mmo = mf.CreateMemOperand(mpi, .Load, LLT.Scalar(fldSize * 8), (uint64)fldSize);
			value = dag.GetMemIntrinsicNode(X86ISD.FLD, loc, tys, ops, theVT, mmo);
			chain = value.GetValue(1);
		}
		// Build the FP_TO_INT*_IN_MEM
		let mmo = mf.CreateMemOperand(mpi, .Store, LLT.Scalar(memSize * 8), (uint64)memSize);
		SDValue[?] ops = .(chain, value, stackSlot);
		let fist = dag.GetMemIntrinsicNode(X86ISD.FP_TO_INT_IN_MEM, loc, dag.GetVTList(MVT.Other), ops, dstTy, mmo);
		var res = dag.GetLoad(op.Type, loc, fist, stackSlot, mpi);
		chain = res.GetValue(1);
		// If we need an unsigned fixup, XOR the result with adjust.
		if (unsignedFixup)
			res = dag.GetNode(ISD.XOR, loc, MVT.i64, res, adjust);
		return res;
	}

	/// If we're called by the type legalizer, handle a few cases.
	/// The default behavior is to truncate one step, concatenate, and then
	/// truncate the remainder. We'd rather produce two 64-bit results and
	/// concatenate those.
	/// Pre-AVX512 (or prefer-256bit) see if we can make use of PACKSS/PACKUS.
	/// Pre-AVX512 see if we can make use of PACKSS/PACKUS.
	/// Otherwise let default legalization handle it.
	/// Attempt to truncate with PACKUS/PACKSS even on AVX512 if we'd have to
	/// concat from subvectors to use VPTRUNC etc.
	/// vpmovqb/w/d, vpmovdb/w, vpmovwb
	/// word to byte only under BWI. Otherwise we have to promoted to v16i32
	/// and then truncate that. But we should only do that if we haven't been
	/// asked to avoid 512-bit vectors. The actual promotion to v16i32 will be
	/// handled by isel patterns.
	/// Handle truncation of V256 to V128 using shuffles.
	/// On AVX2, v4i64 -> v4i32 becomes VPERMD.
	/// On AVX2, v8i32 -> v8i16 becomes PSHUFB.
	/// The PSHUFB mask:
	/// We can leverage the specific way the "cvttps2dq/cvttpd2dq" instruction
	/// behaves on out of range inputs to generate optimized conversions.
	static SDValue ExpandFPTOUINTSSE(MVT type, SDValue src, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		let srcVT = src.SimpleType;
		int dstBits = type.ScalarBits;
		// Calculate the converted result for values in the range 0 to
		// 2^31-1 ("Small") and from 2^31 to 2^32-1 ("Big").
		let small = dag.GetNode(X86ISD.CVTTP2SI, loc, type, src);
		let big = dag.GetNode(X86ISD.CVTTP2SI, loc, type, dag.GetNode(ISD.FSUB, loc, srcVT, src, dag.GetConstantFP(2147483648.0f, loc, srcVT)));
		// The "CVTTP2SI" instruction conveniently sets the sign bit if
		// and only if the value was out of range. So we can use that
		// as our indicator that we rather use "Big" instead of "Small".
		// Use "Small" if "IsOverflown" has all bits cleared
		// and "0x80000000 | Big" if all bits in "IsOverflown" are set.
		// AVX1 can't use the signsplat masking for 256-bit vectors - we have to
		// use the slightly slower blendv select instead.
		if ((type == MVT.v8i32) && !subtarget.HasAVX2)
		{
			let overflow = dag.GetNode(ISD.OR, loc, type, small, big);
			return dag.GetNode(X86ISD.BLENDV, loc, type, small, overflow, small);
		}
		let isOverflown = dag.GetNode(X86ISD.VSRAI, loc, type, small, dag.GetTargetConstant((uint64)(dstBits - 1), loc, MVT.i8));
		return dag.GetNode(ISD.OR, loc, type, small, dag.GetNode(ISD.AND, loc, type, big, isOverflown));
	}

	SDValue LowerFPTOINT(SDValue op, SelectionDAG dag)
	{
		let isStrict = op.mNode.IsStrictFPOpcode;
		let isSigned = (op.Opcode == ISD.FP_TO_SINT) || (op.Opcode == ISD.STRICT_FP_TO_SINT);
		let hasVLX = mSubtarget.HasVLX;
		let type = op.mNode.GetSimpleType(0);
		var src = op[isStrict ? 1 : 0];
		var chain = isStrict ? op.mNode[0] : SDValue();
		let srcVT = src.SimpleType;
		SDLoc loc = op;
		SDValue res = default;
		if (IsSoftF16(srcVT, mSubtarget))
		{
			let nvt = type.IsVector ? MVT.Vector(MVT.f32, type.Count) : MVT.f32;
			if (isStrict)
			{
				return dag.GetNode(op.Opcode, loc, EVT[?](type, MVT.Other), SDValue[?](chain, dag.GetNode(ISD.STRICT_FP_EXTEND, loc, EVT[?](nvt, MVT.Other),
					SDValue[?](chain, src))));
			}
			return dag.GetNode(op.Opcode, loc, type, dag.GetNode(ISD.FP_EXTEND, loc, nvt, src));
		}
		else if (IsTypeLegal(srcVT) && IsLegalConversion(type, srcVT, isSigned, mSubtarget))
			return op;
		if (type.IsVector)
		{
			if ((type == MVT.v2i1) && (srcVT == MVT.v2f64))
			{
				var resVT = MVT.v4i32;
				var truncVT = MVT.v4i1;
				int32 opc = 0;
				if (isStrict)
					opc = isSigned ? X86ISD.STRICT_CVTTP2SI : X86ISD.STRICT_CVTTP2UI;
				else
					opc = isSigned ? X86ISD.CVTTP2SI : X86ISD.CVTTP2UI;
				if (!isSigned && !hasVLX)
				{
					// Widen to 512-bits.
					resVT = MVT.v8i32;
					truncVT = MVT.v8i1;
					opc = op.Opcode;
					// Need to concat with zero vector for strict fp to avoid spurious
					// exceptions.
					// TODO: Should we just do this for non-strict as well?
					let tmp = isStrict ? dag.GetConstantFP(0.0, loc, MVT.v8f64) : dag.GetUndef(MVT.v8f64);
					src = dag.GetNode(ISD.INSERT_SUBVECTOR, loc, MVT.v8f64, tmp, src, dag.GetVectorIdxConstant(0, loc));
				}
				if (isStrict)
				{
					res = dag.GetNode(opc, loc, EVT[?](resVT, MVT.Other), SDValue[?](chain, src));
					chain = res.GetValue(1);
				}
				else
					res = dag.GetNode(opc, loc, resVT, src);
				res = dag.GetNode(ISD.TRUNCATE, loc, truncVT, res);
				res = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, MVT.v2i1, res, dag.GetVectorIdxConstant(0, loc));
				if (isStrict)
					return dag.GetMergeValues(SDValue[?](res, chain), loc);
				return res;
			}
			if (mSubtarget.HasFP16 && (srcVT.Scalar == MVT.f16))
			{
				if ((hasVLX && ((type == MVT.v8i16) || (type == MVT.v16i16))) || (type == MVT.v32i16))
					return op;
				var resVT = type;
				let eleVT = type.Scalar;
				if (eleVT != MVT.i64)
					resVT = (eleVT == MVT.i32) ? MVT.v4i32 : MVT.v8i16;
				if ((srcVT == MVT.v2f16) || (srcVT == MVT.v4f16))
				{
					let tmp = isStrict ? dag.GetConstantFP(0.0, loc, srcVT) : dag.GetUndef(srcVT);
					let ops = scope List<SDValue>()..Resize((srcVT == MVT.v2f16) ? 4 : 2, tmp);
					ops[0] = src;
					src = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v8f16, ops);
				}
				if (!hasVLX)
				{
					// Widen to 512-bits.
					int intSize = eleVT.Bits;
					int num = (intSize > 16) ? (512 / intSize) : 32;
					resVT = MVT.Vector(eleVT, num);
					src = WidenSubVector(MVT.Vector(MVT.f16, num), src, isStrict, mSubtarget, dag, loc);
				}
				if (isStrict)
				{
					res = dag.GetNode(isSigned ? X86ISD.STRICT_CVTTP2SI : X86ISD.STRICT_CVTTP2UI, loc, EVT[?](resVT, MVT.Other), SDValue[?](chain, src));
					chain = res.GetValue(1);
				}
				else
					res = dag.GetNode(isSigned ? X86ISD.CVTTP2SI : X86ISD.CVTTP2UI, loc, resVT, src);
				// TODO: Need to add exception check code for strict FP.
				if (eleVT.Bits < 16)
				{
					if (hasVLX)
						resVT = MVT.Vector(eleVT, 8);
					res = dag.GetNode(ISD.TRUNCATE, loc, resVT, res);
				}
				if (resVT != type)
					res = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, res, dag.GetVectorIdxConstant(0, loc));
				if (isStrict)
					return dag.GetMergeValues(SDValue[?](res, chain), loc);
				return res;
			}
			// v8f32/v16f32/v8f64->v8i16/v16i16 need to widen first.
			if (type.Scalar == MVT.i16)
			{
				let nvt = MVT.Vector(MVT.i32, type.Count);
				if (isStrict)
				{
					res = dag.GetNode(isSigned ? ISD.STRICT_FP_TO_SINT : ISD.STRICT_FP_TO_UINT, loc, EVT[?](nvt, MVT.Other), SDValue[?](chain, src));
					chain = res.GetValue(1);
				}
				else
					res = dag.GetNode(isSigned ? ISD.FP_TO_SINT : ISD.FP_TO_UINT, loc, nvt, src);
				// TODO: Need to add exception check code for strict FP.
				res = dag.GetNode(ISD.TRUNCATE, loc, type, res);
				if (isStrict)
					return dag.GetMergeValues(SDValue[?](res, chain), loc);
				return res;
			}
			// v8f64->v8i32 is legal, but we need v8i32 to be custom for v8f32.
			if ((type == MVT.v8i32) && (srcVT == MVT.v8f64))
				return op;
			// Widen vXi32 fp_to_uint with avx512f to 512-bit source.
			if (((type == MVT.v4i32) || (type == MVT.v8i32)) && ((srcVT == MVT.v4f64) || (srcVT == MVT.v4f32) || (srcVT == MVT.v8f32)) && mSubtarget.UseAVX512Regs)
			{
				let wideVT = (srcVT == MVT.v4f64) ? MVT.v8f64 : MVT.v16f32;
				let resVT = (srcVT == MVT.v4f64) ? MVT.v8i32 : MVT.v16i32;
				// Need to concat with zero vector for strict fp to avoid spurious
				// exceptions.
				// TODO: Should we just do this for non-strict as well?
				let tmp = isStrict ? dag.GetConstantFP(0.0, loc, wideVT) : dag.GetUndef(wideVT);
				src = dag.GetNode(ISD.INSERT_SUBVECTOR, loc, wideVT, tmp, src, dag.GetVectorIdxConstant(0, loc));
				if (isStrict)
				{
					res = dag.GetNode(ISD.STRICT_FP_TO_UINT, loc, EVT[?](resVT, MVT.Other), SDValue[?](chain, src));
					chain = res.GetValue(1);
				}
				else
					res = dag.GetNode(ISD.FP_TO_UINT, loc, resVT, src);
				res = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, res, dag.GetVectorIdxConstant(0, loc));
				if (isStrict)
					return dag.GetMergeValues(SDValue[?](res, chain), loc);
				return res;
			}
			// Widen vXi64 fp_to_uint/fp_to_sint with avx512dq to 512-bit source.
			if (((type == MVT.v2i64) || (type == MVT.v4i64)) && ((srcVT == MVT.v2f64) || (srcVT == MVT.v4f64) || (srcVT == MVT.v4f32)) &&
				mSubtarget.UseAVX512Regs && mSubtarget.HasDQI)
			{
				let wideVT = (srcVT == MVT.v4f32) ? MVT.v8f32 : MVT.v8f64;
				// Need to concat with zero vector for strict fp to avoid spurious
				// exceptions.
				// TODO: Should we just do this for non-strict as well?
				let tmp = isStrict ? dag.GetConstantFP(0.0, loc, wideVT) : dag.GetUndef(wideVT);
				src = dag.GetNode(ISD.INSERT_SUBVECTOR, loc, wideVT, tmp, src, dag.GetVectorIdxConstant(0, loc));
				if (isStrict)
				{
					res = dag.GetNode(op.Opcode, loc, EVT[?](MVT.v8i64, MVT.Other), SDValue[?](chain, src));
					chain = res.GetValue(1);
				}
				else
					res = dag.GetNode(op.Opcode, loc, MVT.v8i64, src);
				res = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, res, dag.GetVectorIdxConstant(0, loc));
				if (isStrict)
					return dag.GetMergeValues(SDValue[?](res, chain), loc);
				return res;
			}
			if ((type == MVT.v2i64) && (srcVT == MVT.v2f32))
			{
				if (!mSubtarget.HasVLX)
				{
					// Non-strict nodes without VLX can we widened to v4f32->v4i64 by type
					// legalizer and then widened again by vector op legalization.
					if (!isStrict)
						return default;
					let zero = dag.GetConstantFP(0.0, loc, MVT.v2f32);
					var tmp = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v8f32, SDValue[?](src, zero, zero, zero));
					tmp = dag.GetNode(op.Opcode, loc, EVT[?](MVT.v8i64, MVT.Other), SDValue[?](chain, tmp));
					let chain = tmp.GetValue(1);
					tmp = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, MVT.v2i64, tmp, dag.GetVectorIdxConstant(0, loc));
					return dag.GetMergeValues(SDValue[?](tmp, chain), loc);
				}
				let tmp = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v4f32, src, dag.GetUndef(MVT.v2f32));
				if (isStrict)
				{
					int32 opc = isSigned ? X86ISD.STRICT_CVTTP2SI : X86ISD.STRICT_CVTTP2UI;
					return dag.GetNode(opc, loc, EVT[?](type, MVT.Other), SDValue[?](op.mNode[0], tmp));
				}
				int32 opc = isSigned ? X86ISD.CVTTP2SI : X86ISD.CVTTP2UI;
				return dag.GetNode(opc, loc, type, tmp);
			}
			// Generate optimized instructions for pre AVX512 unsigned conversions from
			// vXf32 to vXi32.
			if (((type == MVT.v4i32) && (srcVT == MVT.v4f32)) || ((type == MVT.v4i32) && (srcVT == MVT.v4f64)) || ((type == MVT.v8i32) && (srcVT == MVT.v8f32)))
				return ExpandFPTOUINTSSE(type, src, loc, dag, mSubtarget);
			return default;
		}
		let useSSEReg = IsScalarFPTypeInSSEReg(srcVT);
		if (!isSigned && useSSEReg)
		{
			// Conversions from f32/f64 with AVX512 should be legal.
			if (mSubtarget.HasAVX512)
				return op;
			// We can leverage the specific way the "cvttss2si/cvttsd2si" instruction
			// behaves on out of range inputs to generate optimized conversions.
			if (!isStrict && (((type == MVT.i32) && !mSubtarget.Is64Bit) || ((type == MVT.i64) && mSubtarget.Is64Bit)))
			{
				int dstBits = type.ScalarBits;
				let uIntLimit = APInt.SignedMin(dstBits);
				let floatOffset = dag.GetNode(ISD.UINT_TO_FP, loc, srcVT, dag.GetConstant(uIntLimit, loc, type));
				let srcVecVT = MVT.Vector(srcVT, 128 / srcVT.ScalarBits);
				// Calculate the converted result for values in the range:
				// (i32) 0 to 2^31-1 ("Small") and from 2^31 to 2^32-1 ("Big").
				// (i64) 0 to 2^63-1 ("Small") and from 2^63 to 2^64-1 ("Big").
				let small = dag.GetNode(X86ISD.CVTTS2SI, loc, type, dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, srcVecVT, src));
				let big = dag.GetNode(X86ISD.CVTTS2SI, loc, type, dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, srcVecVT, dag.GetNode(ISD.FSUB, loc, srcVT, src,
					floatOffset)));
				// The "CVTTS2SI" instruction conveniently sets the sign bit if
				// and only if the value was out of range. So we can use that
				// as our indicator that we rather use "Big" instead of "Small".
				// Use "Small" if "IsOverflown" has all bits cleared
				// and "0x80000000 | Big" if all bits in "IsOverflown" are set.
				let isOverflown = dag.GetNode(ISD.SRA, loc, type, small, dag.GetConstant((uint64)(dstBits - 1), loc, MVT.i8));
				return dag.GetNode(ISD.OR, loc, type, small, dag.GetNode(ISD.AND, loc, type, big, isOverflown));
			}
			// Use default expansion for i64.
			if (type == MVT.i64)
				return default;
			// Promote i32 to i64 and use a signed operation on 64-bit targets.
			// FIXME: This does not generate an invalid exception if the input does not
			// fit in i32. PR44019
			if (mSubtarget.Is64Bit)
			{
				if (isStrict)
				{
					res = dag.GetNode(ISD.STRICT_FP_TO_SINT, loc, EVT[?](MVT.i64, MVT.Other), SDValue[?](chain, src));
					chain = res.GetValue(1);
				}
				else
					res = dag.GetNode(ISD.FP_TO_SINT, loc, MVT.i64, src);
				res = dag.GetNode(ISD.TRUNCATE, loc, type, res);
				if (isStrict)
					return dag.GetMergeValues(SDValue[?](res, chain), loc);
				return res;
			}
			// Use default expansion for SSE1/2 targets without SSE3. With SSE3 we can
			// use fisttp which will be handled later.
			if (!mSubtarget.HasSSE3)
				return default;
		}
		// Promote i16 to i32 if we can use a SSE operation or the type is f128.
		// FIXME: This does not generate an invalid exception if the input does not
		// fit in i16. PR44019
		if ((type == MVT.i16) && (useSSEReg || (srcVT == MVT.f128)))
		{
			if (isStrict)
			{
				res = dag.GetNode(ISD.STRICT_FP_TO_SINT, loc, EVT[?](MVT.i32, MVT.Other), SDValue[?](chain, src));
				chain = res.GetValue(1);
			}
			else
				res = dag.GetNode(ISD.FP_TO_SINT, loc, MVT.i32, src);
			res = dag.GetNode(ISD.TRUNCATE, loc, type, res);
			if (isStrict)
				return dag.GetMergeValues(SDValue[?](res, chain), loc);
			return res;
		}
		// If this is a FP_TO_SINT using SSEReg we're done.
		if (useSSEReg && isSigned)
			return op;
		// fp128 needs to use a libcall.
		if (srcVT == MVT.f128)
		{
			let lc = isSigned ? RTLIB.GetFPToSInt(srcVT, type) : RTLIB.GetFPToUInt(srcVT, type);
			MakeLibCallOptions callOptions = default;
			let tmp = MakeLibCall(dag, lc, type, src, callOptions, loc, chain);
			if (isStrict)
				return dag.GetMergeValues(SDValue[?](tmp.result, tmp.chain), loc);
			return tmp.result;
		}
		// Fall back to X87.
		let v = FPTOINTHelper(op, dag, isSigned, ref chain);
		if (v.IsValid)
		{
			if (isStrict)
				return dag.GetMergeValues(SDValue[?](v, chain), loc);
			return v;
		}
		Runtime.FatalError("Expected FP_TO_INTHelper to handle all remaining cases.");
	}

	SDValue LowerLRINTLLRINT(SDValue op, SelectionDAG dag)
	{
		let src = op[0];
		let dstVT = op.SimpleType;
		let srcVT = src.SimpleType;
		if (srcVT.IsVector)
			return (dstVT.Scalar == MVT.i32) ? op : SDValue();
		if (srcVT == MVT.f16)
			return default;
		// If the source is in an SSE register, the node is Legal.
		if (IsScalarFPTypeInSSEReg(srcVT))
			return op;
		return LRINTLLRINTHelper(op.mNode, dag);
	}

	SDValue LRINTLLRINTHelper(SDNode n, SelectionDAG dag)
	{
		let dstVT = n.GetType(0);
		var src = n[0];
		let srcVT = src.Type;
		if ((srcVT != MVT.f32) && (srcVT != MVT.f64) && (srcVT != MVT.f80))
		{
			// f16 must be promoted before using the lowering in this routine.
			// fp128 does not use this lowering.
			return default;
		}
		SDLoc loc = n;
		var chain = dag.EntryNode;
		let useSSE = IsScalarFPTypeInSSEReg(srcVT);
		// If we're converting from SSE, the stack slot needs to hold both types.
		// Otherwise it only needs to hold the DstVT.
		let otherVT = useSSE ? srcVT : dstVT;
		let stackPtr = dag.CreateStackTemporary(dstVT, otherVT);
		let spfi = ((FrameIndexSDNode)stackPtr.mNode).mIndex;
		let mpi = MachinePointerInfo.FixedStack(dag.mMF, spfi);
		if (useSSE)
		{
			chain = dag.GetStore(chain, loc, src, stackPtr, mpi);
			let tys = dag.GetVTList(MVT.f80, MVT.Other);
			SDValue[?] ops = .(chain, stackPtr);
			src = dag.GetMemIntrinsicNode(X86ISD.FLD, loc, tys, ops, srcVT, mpi, 0, .Load);
			chain = src.GetValue(1);
		}
		SDValue[?] storeOps = .(chain, src, stackPtr);
		chain = dag.GetMemIntrinsicNode(X86ISD.FIST, loc, dag.GetVTList(MVT.Other), storeOps, dstVT, mpi, 0, .Store);
		return dag.GetLoad(dstVT, loc, chain, stackPtr, mpi);
	}

	SDValue LowerFPTOINTSAT(SDValue op, SelectionDAG dag)
	{
		// This is based on the TargetLowering::expandFP_TO_INT_SAT implementation,
		// but making use of X86 specifics to produce better instruction sequences.
		let node = op.mNode;
		let isSigned = node.mOpcode == ISD.FP_TO_SINT_SAT;
		int32 fpToIntOpcode = isSigned ? ISD.FP_TO_SINT : ISD.FP_TO_UINT;
		SDLoc loc = SDValue(node, 0);
		let src = node[0];
		// There are three types involved here: SrcVT is the source floating point
		// type, DstVT is the type of the result, and TmpVT is the result of the
		// intermediate FP_TO_*INT operation we'll use (which may be a promotion of
		// DstVT).
		let srcVT = src.Type;
		let dstVT = node.GetType(0);
		var tmpVT = dstVT;
		// This code is only for floats and doubles. Fall back to generic code for
		// anything else.
		if (!IsScalarFPTypeInSSEReg(srcVT) || IsSoftF16(srcVT, mSubtarget))
			return default;
		let satVT = ((VTSDNode)node[1].mNode).mVT;
		int satWidth = satVT.ScalarBits;
		int dstWidth = dstVT.ScalarBits;
		int tmpWidth = tmpVT.ScalarBits;
		// Promote result of FP_TO_*INT to at least 32 bits.
		if (tmpWidth < 32)
		{
			tmpVT = MVT.i32;
			tmpWidth = 32;
		}
		// Promote conversions to unsigned 32-bit to 64-bit, because it will allow
		// us to use a native signed conversion instead.
		if ((satWidth == 32) && !isSigned && mSubtarget.Is64Bit)
		{
			tmpVT = MVT.i64;
			tmpWidth = 64;
		}
		// If the saturation width is smaller than the size of the temporary result,
		// we can always use signed conversion, which is native.
		if (satWidth < tmpWidth)
			fpToIntOpcode = ISD.FP_TO_SINT;
		// Determine minimum and maximum integer values and their corresponding
		// floating-point values.
		APInt minInt = default;
		APInt maxInt = default;
		if (isSigned)
		{
			minInt = APInt.SignedMin(satWidth).SExt(dstWidth);
			maxInt = APInt.SignedMax(satWidth).SExt(dstWidth);
		}
		else
		{
			minInt = APInt.Zero(satWidth).ZExt(dstWidth);
			maxInt = APInt.AllOnes(satWidth).ZExt(dstWidth);
		}
		let sem = srcVT.FloatKind;
		let minFloat = APFloat.FromInt(sem, minInt, isSigned, .TowardZero);
		let maxFloat = APFloat.FromInt(sem, maxInt, isSigned, .TowardZero);
		let areExactFloatBounds = SameInteger(minFloat, minInt, isSigned) && SameInteger(maxFloat, maxInt, isSigned);
		let minFloatNode = dag.GetConstantFP(minFloat, loc, srcVT);
		let maxFloatNode = dag.GetConstantFP(maxFloat, loc, srcVT);
		// If the integer bounds are exactly representable as floats, emit a
		// min+max+fptoi sequence. Otherwise use comparisons and selects.
		if (areExactFloatBounds)
		{
			if (dstVT != tmpVT)
			{
				// Clamp by MinFloat from below. If Src is NaN, propagate NaN.
				let minClamped = dag.GetNode(X86ISD.FMAX, loc, srcVT, minFloatNode, src);
				// Clamp by MaxFloat from above. If Src is NaN, propagate NaN.
				let bothClamped = dag.GetNode(X86ISD.FMIN, loc, srcVT, maxFloatNode, minClamped);
				// Convert clamped value to integer.
				let fpToInt = dag.GetNode(fpToIntOpcode, loc, tmpVT, bothClamped);
				// NaN will become INDVAL, with the top bit set and the rest zero.
				// Truncation will discard the top bit, resulting in zero.
				return dag.GetNode(ISD.TRUNCATE, loc, dstVT, fpToInt);
			}
			// Clamp by MinFloat from below. If Src is NaN, the result is MinFloat.
			let minClamped = dag.GetNode(X86ISD.FMAX, loc, srcVT, src, minFloatNode);
			// Clamp by MaxFloat from above. NaN cannot occur.
			let bothClamped = dag.GetNode(X86ISD.FMINC, loc, srcVT, minClamped, maxFloatNode);
			// Convert clamped value to integer.
			let fpToInt = dag.GetNode(fpToIntOpcode, loc, dstVT, bothClamped);
			if (!isSigned)
			{
				// In the unsigned case we're done, because we mapped NaN to MinFloat,
				// which is zero.
				return fpToInt;
			}
			// Otherwise, select zero if Src is NaN.
			let zeroInt = dag.GetConstant(0, loc, dstVT);
			return dag.GetSelectCC(loc, src, src, zeroInt, fpToInt, CondCode.SETUO);
		}
		let minIntNode = dag.GetConstant(minInt, loc, dstVT);
		let maxIntNode = dag.GetConstant(maxInt, loc, dstVT);
		// Result of direct conversion, which may be selected away.
		var fpToInt = dag.GetNode(fpToIntOpcode, loc, tmpVT, src);
		if (dstVT != tmpVT)
		{
			// NaN will become INDVAL, with the top bit set and the rest zero.
			// Truncation will discard the top bit, resulting in zero.
			fpToInt = dag.GetNode(ISD.TRUNCATE, loc, dstVT, fpToInt);
		}
		var select = fpToInt;
		// For signed conversions where we saturate to the same size as the
		// result type of the fptoi instructions, INDVAL coincides with integer
		// minimum, so we don't need to explicitly check it.
		if (!isSigned || (satWidth != tmpVT.ScalarBits))
		{
			// If Src ULT MinFloat, select MinInt. In particular, this also selects
			// MinInt if Src is NaN.
			select = dag.GetSelectCC(loc, src, minFloatNode, minIntNode, select, CondCode.SETULT);
		}
		// If Src OGT MaxFloat, select MaxInt.
		select = dag.GetSelectCC(loc, src, maxFloatNode, maxIntNode, select, CondCode.SETOGT);
		// In the unsigned case we are done, because we mapped NaN to MinInt, which
		// is already zero. The promoted case was already handled above.
		if (!isSigned || (dstVT != tmpVT))
			return select;
		// Otherwise, select 0 if Src is NaN.
		let zeroInt = dag.GetConstant(0, loc, dstVT);
		return dag.GetSelectCC(loc, src, src, zeroInt, select, CondCode.SETUO);
	}
}
