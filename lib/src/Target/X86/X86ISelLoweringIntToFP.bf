// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (integers to floating-point)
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
	/// We can include the %fs segment register in addressing modes.
	/// These models do not result in %fs relative addresses unless
	/// TLS descriptior are used.
	/// Even in the case of TLS descriptors we currently have no way to model
	/// the difference between %fs access and the computations needed for the
	/// offset and returning `true` for TLS-desc currently duplicates both
	/// which is detrimental :-/
	/// Lower SRA_PARTS and friends, which return two i32 values
	/// and take a 2 x i32 value to shift plus a shift amount.
	/// TODO: Can this be moved to general expansion code?
	static SDValue LowerShiftParts(SDValue op, SelectionDAG dag)
	{
		SDValue lo = default;
		SDValue hi = default;
		dag.mTLI.ExpandShiftParts(op.mNode, ref lo, ref hi, dag);
		return dag.GetMergeValues(SDValue[?](lo, hi), op);
	}

	/// Try to use a packed vector operation to handle i64 on 32-bit targets when
	/// AVX512DQ is enabled.
	static SDValue LowerI64IntToFPAVX512DQ(SDValue op, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		let isStrict = op.mNode.IsStrictFPOpcode;
		int opNo = isStrict ? 1 : 0;
		let src = op[opNo];
		let srcVT = src.SimpleType;
		let type = op.SimpleType;
		if (!subtarget.HasDQI || (srcVT != MVT.i64) || subtarget.Is64Bit || ((type != MVT.f32) && (type != MVT.f64)))
			return default;
		// Pack the i64 into a vector, do the operation and extract.
		// Using 256-bit to ensure result is 128-bits for f32 case.
		int numElts = subtarget.HasVLX ? 4 : 8;
		let vecInVT = MVT.Vector(MVT.i64, numElts);
		let vecVT = MVT.Vector(type, numElts);
		let inVec = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, vecInVT, src);
		if (isStrict)
		{
			let cvtVec = dag.GetNode(op.Opcode, loc, EVT[?](vecVT, MVT.Other), SDValue[?](op[0], inVec));
			let chain = cvtVec.GetValue(1);
			let value = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, cvtVec, dag.GetVectorIdxConstant(0, loc));
			return dag.GetMergeValues(SDValue[?](value, chain), loc);
		}
		let cvtVec = dag.GetNode(op.Opcode, loc, vecVT, inVec);
		return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, cvtVec, dag.GetVectorIdxConstant(0, loc));
	}

	/// Try to use a packed vector operation to handle i64 on 32-bit targets.
	static SDValue LowerI64IntToFP16(SDValue op, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		let isStrict = op.mNode.IsStrictFPOpcode;
		let src = op[isStrict ? 1 : 0];
		let srcVT = src.SimpleType;
		let type = op.SimpleType;
		if ((srcVT != MVT.i64) || subtarget.Is64Bit || (type != MVT.f16))
			return default;
		// Pack the i64 into a vector, do the operation and extract.
		let inVec = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v2i64, src);
		if (isStrict)
		{
			let cvtVec = dag.GetNode(op.Opcode, loc, EVT[?](MVT.v2f16, MVT.Other), SDValue[?](op[0], inVec));
			let chain = cvtVec.GetValue(1);
			let value = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, cvtVec, dag.GetVectorIdxConstant(0, loc));
			return dag.GetMergeValues(SDValue[?](value, chain), loc);
		}
		let cvtVec = dag.GetNode(op.Opcode, loc, MVT.v2f16, inVec);
		return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, cvtVec, dag.GetVectorIdxConstant(0, loc));
	}

	static bool UseVectorCast(int32 opcode, MVT fromVT, MVT toVT, X86Subtarget subtarget)
	{
		switch (opcode)
		{
		case ISD.SINT_TO_FP:
			if (!subtarget.HasSSE2 || (fromVT != MVT.v4i32))
				return false;
			// CVTDQ2PS or (V)CVTDQ2PD
			return (toVT == MVT.v4f32) || (subtarget.HasAVX && (toVT == MVT.v4f64));
		case ISD.UINT_TO_FP:
			if (!subtarget.HasAVX512 || (fromVT != MVT.v4i32))
				return false;
			// VCVTUDQ2PS or VCVTUDQ2PD
			return (toVT == MVT.v4f32) || (toVT == MVT.v4f64);
		default:
			return false;
		}
	}

	/// Given a scalar cast operation that is extracted from a vector, try to
	/// vectorize the cast op followed by extraction. This will avoid an expensive
	/// round-trip between XMM and GPR.
	static SDValue VectorizeExtractedCast(SDValue cast, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		// TODO: This could be enhanced to handle smaller integer types by peeking
		// through an extend.
		let extract = cast[0];
		let destVT = cast.SimpleType;
		if ((extract.Opcode != ISD.EXTRACT_VECTOR_ELT) || !(extract[1].mNode is ConstantSDNode))
			return default;
		// See if we have a 128-bit vector cast op for this type of cast.
		var vecOp = extract[0];
		let fromVT = vecOp.SimpleType;
		int numEltsInXMM = 128 / fromVT.ScalarBits;
		let vec128VT = MVT.Vector(fromVT.Scalar, numEltsInXMM);
		let toVT = MVT.Vector(destVT, numEltsInXMM);
		if (!UseVectorCast(cast.Opcode, vec128VT, toVT, subtarget))
			return default;
		// If we are extracting from a non-zero element, first shuffle the source
		// vector to allow extracting from element zero.
		if (!SDPattern.IsNullConstant(extract[1]))
		{
			let mask = scope List<int32>()..Resize(fromVT.Count, -1);
			mask[0] = (int32)extract.GetConstantOperand(1);
			vecOp = dag.GetVectorShuffle(fromVT, loc, vecOp, dag.GetUndef(fromVT), mask);
		}
		// If the source vector is wider than 128-bits, extract the low part. Do not
		// create an unnecessarily wide vector cast op.
		if (fromVT != vec128VT)
			vecOp = Extract128BitVector(vecOp, 0, dag, loc);
		// cast (extelt V, 0) --> extelt (cast (extract_subv V)), 0
		// cast (extelt V, C) --> extelt (cast (extract_subv (shuffle V, [C...]))), 0
		let vCast = dag.GetNode(cast.Opcode, loc, toVT, vecOp);
		return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, destVT, vCast, dag.GetVectorIdxConstant(0, loc));
	}

	/// Given a scalar cast to FP with a cast to integer operand (almost an ftrunc),
	/// try to vectorize the cast ops. This will avoid an expensive round-trip
	/// between XMM and GPR.
	static SDValue LowerFPToIntToFP(SDValue castToFP, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		// TODO: Allow FP_TO_UINT.
		let castToInt = castToFP[0];
		let type = castToFP.SimpleType;
		if ((castToInt.Opcode != ISD.FP_TO_SINT) || type.IsVector)
			return default;
		let intVT = castToInt.SimpleType;
		let x = castToInt[0];
		let srcVT = x.SimpleType;
		if ((srcVT != MVT.f32) && (srcVT != MVT.f64))
			return default;
		// See if we have 128-bit vector cast instructions for this type of cast.
		// We need cvttps2dq/cvttpd2dq and cvtdq2ps/cvtdq2pd.
		if (!subtarget.HasSSE2 || ((type != MVT.f32) && (type != MVT.f64)) || (intVT != MVT.i32))
			return default;
		int srcSize = srcVT.Bits;
		int intSize = intVT.Bits;
		int vtSize = type.Bits;
		let vecSrcVT = MVT.Vector(srcVT, 128 / srcSize);
		let vecIntVT = MVT.Vector(intVT, 128 / intSize);
		let vecVT = MVT.Vector(type, 128 / vtSize);
		// We need target-specific opcodes if this is v2f64 -> v4i32 -> v2f64.
		int32 toIntOpcode = (srcSize != intSize) ? X86ISD.CVTTP2SI : (int32)ISD.FP_TO_SINT;
		int32 toFPOpcode = (intSize != vtSize) ? X86ISD.CVTSI2P : (int32)ISD.SINT_TO_FP;
		// sint_to_fp (fp_to_sint X) --> extelt (sint_to_fp (fp_to_sint (s2v X))), 0
		// We are not defining the high elements (for example, zero them) because
		// that could nullify any performance advantage that we hoped to gain from
		// this vector op hack. We do not expect any adverse effects (like denorm
		// penalties) with cast ops.
		let zeroIdx = dag.GetVectorIdxConstant(0, loc);
		let vecX = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, vecSrcVT, x);
		let vCastToInt = dag.GetNode(toIntOpcode, loc, vecIntVT, vecX);
		let vCastToFP = dag.GetNode(toFPOpcode, loc, vecVT, vCastToInt);
		return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, vCastToFP, zeroIdx);
	}

	static SDValue LowerINTTOFPVXi64(SDValue op, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		let isStrict = op.mNode.IsStrictFPOpcode;
		let type = op.mNode.GetSimpleType(0);
		var src = op.mNode[isStrict ? 1 : 0];
		if (subtarget.HasDQI)
		{
			// With AVX512DQ, but not VLX we need to widen to get a 512-bit result type.
			let wideVT = (type == MVT.v4f32) ? MVT.v8f32 : MVT.v8f64;
			// Need to concat with zero vector for strict fp to avoid spurious
			// exceptions.
			let tmp = isStrict ? dag.GetConstant(0, loc, MVT.v8i64) : dag.GetUndef(MVT.v8i64);
			src = dag.GetNode(ISD.INSERT_SUBVECTOR, loc, MVT.v8i64, tmp, src, dag.GetVectorIdxConstant(0, loc));
			SDValue res = default;
			SDValue chain = default;
			if (isStrict)
			{
				res = dag.GetNode(op.Opcode, loc, EVT[?](wideVT, MVT.Other), SDValue[?](op.mNode[0], src));
				chain = res.GetValue(1);
			}
			else
				res = dag.GetNode(op.Opcode, loc, wideVT, src);
			res = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, res, dag.GetVectorIdxConstant(0, loc));
			if (isStrict)
				return dag.GetMergeValues(SDValue[?](res, chain), loc);
			return res;
		}
		let isSigned = (op.mNode.mOpcode == ISD.SINT_TO_FP) || (op.mNode.mOpcode == ISD.STRICT_SINT_TO_FP);
		if ((type != MVT.v4f32) || isSigned)
			return default;
		let zero = dag.GetConstant(0, loc, MVT.v4i64);
		let one = dag.GetConstant(1, loc, MVT.v4i64);
		let sign = dag.GetNode(ISD.OR, loc, MVT.v4i64, dag.GetNode(ISD.SRL, loc, MVT.v4i64, src, one), dag.GetNode(ISD.AND, loc, MVT.v4i64, src, one));
		var isNeg = dag.GetSetCC(loc, MVT.v4i64, src, zero, CondCode.SETLT);
		let signSrc = dag.GetSelect(loc, MVT.v4i64, isNeg, sign, src);
		let signCvts = scope List<SDValue>()..Resize(4);
		let chains = scope List<SDValue>()..Resize(4);
		for (int i = 0; i != 4; ++i)
		{
			let elt = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, MVT.i64, signSrc, dag.GetVectorIdxConstant((uint64)i, loc));
			if (isStrict)
			{
				signCvts[i] = dag.GetNode(ISD.STRICT_SINT_TO_FP, loc, EVT[?](MVT.f32, MVT.Other), SDValue[?](op[0], elt));
				chains[i] = signCvts[i].GetValue(1);
			}
			else
				signCvts[i] = dag.GetNode(ISD.SINT_TO_FP, loc, MVT.f32, elt);
		}
		let signCvt = dag.GetBuildVector(type, loc, signCvts);
		SDValue slow = default;
		SDValue chain = default;
		if (isStrict)
		{
			chain = dag.GetNode(ISD.TokenFactor, loc, MVT.Other, chains);
			slow = dag.GetNode(ISD.STRICT_FADD, loc, EVT[?](MVT.v4f32, MVT.Other), SDValue[?](chain, signCvt, signCvt));
			chain = slow.GetValue(1);
		}
		else
			slow = dag.GetNode(ISD.FADD, loc, MVT.v4f32, signCvt, signCvt);
		isNeg = dag.GetNode(ISD.TRUNCATE, loc, MVT.v4i32, isNeg);
		let cvt = dag.GetSelect(loc, MVT.v4f32, isNeg, slow, signCvt);
		if (isStrict)
			return dag.GetMergeValues(SDValue[?](cvt, chain), loc);
		return cvt;
	}

	static SDValue PromoteXINTTOFP(SDValue op, SDLoc loc, SelectionDAG dag)
	{
		let isStrict = op.mNode.IsStrictFPOpcode;
		let src = op[isStrict ? 1 : 0];
		let chain = isStrict ? op.mNode[0] : dag.EntryNode;
		let type = op.SimpleType;
		let nvt = type.IsVector ? MVT.Vector(MVT.f32, type.Count) : MVT.f32;
		let rnd = dag.GetIntPtrConstant(0, loc, true);
		if (isStrict)
		{
			return dag.GetNode(ISD.STRICT_FP_ROUND, loc, EVT[?](type, MVT.Other), SDValue[?](chain, dag.GetNode(op.Opcode, loc, EVT[?](nvt, MVT.Other),
				SDValue[?](chain, src)), rnd));
		}
		return dag.GetNode(ISD.FP_ROUND, loc, type, dag.GetNode(op.Opcode, loc, nvt, src), rnd);
	}

	static bool IsLegalConversion(MVT type, MVT floatVT, bool isSigned, X86Subtarget subtarget)
	{
		if ((floatVT.Scalar != MVT.f16) || subtarget.HasVLX)
		{
			if ((type == MVT.v4i32) && subtarget.HasSSE2 && isSigned)
				return true;
			if ((type == MVT.v8i32) && subtarget.HasAVX && isSigned)
				return true;
		}
		if (subtarget.HasVLX && ((type == MVT.v4i32) || (type == MVT.v8i32)))
			return true;
		if (subtarget.UseAVX512Regs)
		{
			if (type == MVT.v16i32)
				return true;
			if ((type == MVT.v8i64) && (floatVT == MVT.v8f16) && subtarget.HasFP16)
				return true;
			if ((type == MVT.v8i64) && subtarget.HasDQI)
				return true;
		}
		if (subtarget.HasDQI && subtarget.HasVLX && ((type == MVT.v2i64) || (type == MVT.v4i64)))
			return true;
		return false;
	}

	SDValue LowerSINTTOFP(SDValue op, SelectionDAG dag)
	{
		let isStrict = op.mNode.IsStrictFPOpcode;
		int opNo = isStrict ? 1 : 0;
		let src = op[opNo];
		var chain = isStrict ? op.mNode[0] : dag.EntryNode;
		let srcVT = src.SimpleType;
		let type = op.SimpleType;
		SDLoc loc = op;
		if (IsSoftF16(type, mSubtarget))
			return PromoteXINTTOFP(op, loc, dag);
		else if (IsLegalConversion(srcVT, type, true, mSubtarget))
			return op;
		if (mSubtarget.IsTargetWin64 && (srcVT == MVT.i128))
			CodeGenError.Fatal("conversion of i128 for Windows");
		let extract = VectorizeExtractedCast(op, loc, dag, mSubtarget);
		if (extract.IsValid)
			return extract;
		let r = LowerFPToIntToFP(op, loc, dag, mSubtarget);
		if (r.IsValid)
			return r;
		if (srcVT.IsVector)
		{
			if ((srcVT == MVT.v2i32) && (type == MVT.v2f64))
			{
				// Note: Since v2f64 is a legal type. We don't need to zero extend the
				// source for strict FP.
				if (isStrict)
				{
					return dag.GetNode(X86ISD.STRICT_CVTSI2P, loc, EVT[?](type, MVT.Other), SDValue[?](chain, dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v4i32, src,
						dag.GetUndef(srcVT))));
				}
				return dag.GetNode(X86ISD.CVTSI2P, loc, type, dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v4i32, src, dag.GetUndef(srcVT)));
			}
			if ((srcVT == MVT.v2i64) || (srcVT == MVT.v4i64))
				return LowerINTTOFPVXi64(op, loc, dag, mSubtarget);
			return default;
		}
		let useSSEReg = IsScalarFPTypeInSSEReg(type);
		// These are really Legal; return the operand so the caller accepts it as
		// Legal.
		if ((srcVT == MVT.i32) && useSSEReg)
			return op;
		if ((srcVT == MVT.i64) && useSSEReg && mSubtarget.Is64Bit)
			return op;
		let v = LowerI64IntToFPAVX512DQ(op, loc, dag, mSubtarget);
		if (v.IsValid)
			return v;
		let v = LowerI64IntToFP16(op, loc, dag, mSubtarget);
		if (v.IsValid)
			return v;
		// SSE doesn't have an i16 conversion so we need to promote.
		if ((srcVT == MVT.i16) && (useSSEReg || (type == MVT.f128)))
		{
			let ext = dag.GetNode(ISD.SIGN_EXTEND, loc, MVT.i32, src);
			if (isStrict)
				return dag.GetNode(ISD.STRICT_SINT_TO_FP, loc, EVT[?](type, MVT.Other), SDValue[?](chain, ext));
			return dag.GetNode(ISD.SINT_TO_FP, loc, type, ext);
		}
		if ((type == MVT.f128) || !mSubtarget.HasX87)
			return default;
		var valueToStore = src;
		if ((srcVT == MVT.i64) && mSubtarget.HasSSE2 && !mSubtarget.Is64Bit)
			valueToStore = dag.GetBitcast(MVT.f64, valueToStore);
		int size = EVT(srcVT).StoreSize;
		let alignment = (uint64)size;
		let mf = dag.mMF;
		let ptrVT = GetPointerTy(mf.DataLayout);
		let ssfi = mf.mFrame.CreateObject(size, alignment, false);
		let mpi = MachinePointerInfo.FixedStack(dag.mMF, ssfi);
		let stackSlot = dag.GetFrameIndex(ssfi, ptrVT);
		chain = dag.GetStore(chain, loc, valueToStore, stackSlot, mpi, alignment);
		let tmp = BuildFILD(type, srcVT, loc, chain, stackSlot, mpi, alignment, dag);
		if (isStrict)
			return dag.GetMergeValues(SDValue[?](tmp.0, tmp.1), loc);
		return tmp.0;
	}

	(SDValue, SDValue) BuildFILD(EVT dstVT, EVT srcVT, SDLoc loc, SDValue chain, SDValue pointer, MachinePointerInfo ptrInfo, uint64 alignment,
		SelectionDAG dag)
	{
		var chain;
		// Build the FILD
		SDVTList tys = default;
		let useSSE = IsScalarFPTypeInSSEReg(dstVT);
		if (useSSE)
			tys = dag.GetVTList(MVT.f80, MVT.Other);
		else
			tys = dag.GetVTList(dstVT, MVT.Other);
		SDValue[?] fildOps = .(chain, pointer);
		var result = dag.GetMemIntrinsicNode(X86ISD.FILD, loc, tys, fildOps, srcVT, ptrInfo, alignment, .Load);
		chain = result.GetValue(1);
		if (useSSE)
		{
			let mf = dag.mMF;
			int ssfiSize = dstVT.StoreSize;
			let ssfi = mf.mFrame.CreateObject(ssfiSize, (uint64)ssfiSize, false);
			let ptrVT = GetPointerTy(mf.DataLayout);
			let stackSlot = dag.GetFrameIndex(ssfi, ptrVT);
			tys = dag.GetVTList(MVT.Other);
			SDValue[?] fstOps = .(chain, result, stackSlot);
			let storeMMO = dag.mMF.CreateMemOperand(MachinePointerInfo.FixedStack(dag.mMF, ssfi), .Store, LLT.Scalar(ssfiSize * 8), (uint64)ssfiSize);
			chain = dag.GetMemIntrinsicNode(X86ISD.FST, loc, tys, fstOps, dstVT, storeMMO);
			result = dag.GetLoad(dstVT, loc, chain, stackSlot, MachinePointerInfo.FixedStack(dag.mMF, ssfi));
			chain = result.GetValue(1);
		}
		return (result, chain);
	}

	/// 64-bit unsigned integer to double expansion.
	static SDValue LowerUINTTOFPI64(SDValue op, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		// We can't use this algorithm for strict fp. It produces -0.0 instead of +0.0
		// when converting 0 when rounding toward negative infinity. Caller will
		// fall back to Expand for when i64 or is legal or use FILD in 32-bit mode.
		// This algorithm is not obvious. Here it is what we're trying to output:
		// movq       %rax,  %xmm0
		// punpckldq  (c0),  %xmm0  // c0: (uint4){ 0x43300000U, 0x45300000U, 0U, 0U }
		// subpd      (c1),  %xmm0  // c1: (double2){ 0x1.0p52, 0x1.0p52 * 0x1.0p32 }
		// #ifdef __SSE3__
		// haddpd   %xmm0, %xmm0
		// #else
		// pshufd   $0x4e, %xmm0, %xmm1
		// addpd    %xmm1, %xmm0
		// #endif
		let context = dag.mContext;
		// Build some magic constants.
		const int32[?] cv0 = .(0x43300000, 0x45300000, 0, 0);
		let c0 = ConstantVectorOf(context, cv0);
		let ptrVT = dag.mTLI.GetPointerTy(dag.mDataLayout);
		let cpIdx0 = dag.GetConstantPool(c0, ptrVT, 16);
		let cv1 = scope List<Constant>();
		cv1.Add(ConstantFP.Get(EVT(MVT.f64).GetType(context), APFloat(FloatKind.Double, APInt(64, 0x4330000000000000))));
		cv1.Add(ConstantFP.Get(EVT(MVT.f64).GetType(context), APFloat(FloatKind.Double, APInt(64, 0x4530000000000000))));
		let c1 = ConstantAggregate.Get((Span<Constant>)cv1);
		let cpIdx1 = dag.GetConstantPool(c1, ptrVT, 16);
		// Load the 64-bit value into an XMM register.
		let xr1 = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v2i64, op[0]);
		let cLod0 = dag.GetLoad(MVT.v4i32, loc, dag.EntryNode, cpIdx0, MachinePointerInfo.ConstantPool(dag.mMF), 16);
		let unpck1 = GetUnpackl(dag, loc, MVT.v4i32, dag.GetBitcast(MVT.v4i32, xr1), cLod0);
		let cLod1 = dag.GetLoad(MVT.v2f64, loc, cLod0.GetValue(1), cpIdx1, MachinePointerInfo.ConstantPool(dag.mMF), 16);
		let xr2f = dag.GetBitcast(MVT.v2f64, unpck1);
		// TODO: Are there any fast-math-flags to propagate here?
		let sub = dag.GetNode(ISD.FSUB, loc, MVT.v2f64, xr2f, cLod1);
		SDValue result = default;
		if (subtarget.HasSSE3 && ShouldUseHorizontalOp(true, dag, subtarget))
			result = dag.GetNode(X86ISD.FHADD, loc, MVT.v2f64, sub, sub);
		else
		{
			let shuffle = dag.GetVectorShuffle(MVT.v2f64, loc, sub, sub, int32[?](1, -1));
			result = dag.GetNode(ISD.FADD, loc, MVT.v2f64, shuffle, sub);
		}
		result = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, MVT.f64, result, dag.GetVectorIdxConstant(0, loc));
		return result;
	}

	/// 32-bit unsigned integer to float expansion.
	static SDValue LowerUINTTOFPI32(SDValue op, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		int opNo = op.mNode.IsStrictFPOpcode ? 1 : 0;
		// FP constant to bias correct the final result.
		let bias = dag.GetConstantFP(APFloat(FloatKind.Double, APInt(64, 0x4330000000000000)), loc, MVT.f64);
		// Load the 32-bit value into an XMM register.
		var load = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v4i32, op[opNo]);
		// Zero out the upper parts of the register.
		load = GetShuffleVectorZeroOrUndef(load, 0, true, subtarget, dag);
		// Or the load with the bias.
		var or = dag.GetNode(ISD.OR, loc, MVT.v2i64, dag.GetBitcast(MVT.v2i64, load), dag.GetBitcast(MVT.v2i64, dag.GetNode(ISD.SCALAR_TO_VECTOR, loc,
			MVT.v2f64, bias)));
		or = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, MVT.f64, dag.GetBitcast(MVT.v2f64, or), dag.GetVectorIdxConstant(0, loc));
		if (op.mNode.IsStrictFPOpcode)
		{
			// Subtract the bias.
			// TODO: Are there any fast-math-flags to propagate here?
			let chain = op[0];
			let sub = dag.GetNode(ISD.STRICT_FSUB, loc, EVT[?](MVT.f64, MVT.Other), SDValue[?](chain, or, bias));
			if (op.Type == sub.Type)
				return sub;
			// Handle final rounding.
			let resultPair = dag.GetStrictFPExtendOrRound(sub, sub.GetValue(1), loc, op.SimpleType);
			return dag.GetMergeValues(SDValue[?](resultPair.value, resultPair.chain), loc);
		}
		// Subtract the bias.
		// TODO: Are there any fast-math-flags to propagate here?
		let sub = dag.GetNode(ISD.FSUB, loc, MVT.f64, or, bias);
		// Handle final rounding.
		return dag.GetFPExtendOrRound(sub, loc, op.SimpleType);
	}

	static SDValue LowerUINTTOFPV2i32(SDValue op, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		if (op.SimpleType != MVT.v2f64)
			return default;
		let isStrict = op.mNode.IsStrictFPOpcode;
		var n0 = op[isStrict ? 1 : 0];
		if (subtarget.HasAVX512)
		{
			if (!subtarget.HasVLX)
			{
				// Let generic type legalization widen this.
				if (!isStrict)
					return default;
				// Otherwise pad the integer input with 0s and widen the operation.
				n0 = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v4i32, n0, dag.GetConstant(0, loc, MVT.v2i32));
				var res = dag.GetNode(op.mNode.mOpcode, loc, EVT[?](MVT.v4f64, MVT.Other), SDValue[?](op[0], n0));
				let chain = res.GetValue(1);
				res = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, MVT.v2f64, res, dag.GetVectorIdxConstant(0, loc));
				return dag.GetMergeValues(SDValue[?](res, chain), loc);
			}
			// Legalize to v4i32 type.
			n0 = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v4i32, n0, dag.GetUndef(MVT.v2i32));
			if (isStrict)
				return dag.GetNode(X86ISD.STRICT_CVTUI2P, loc, EVT[?](MVT.v2f64, MVT.Other), SDValue[?](op[0], n0));
			return dag.GetNode(X86ISD.CVTUI2P, loc, MVT.v2f64, n0);
		}
		// Zero extend to 2i64, OR with the floating point representation of 2^52.
		// This gives us the floating point equivalent of 2^52 + the i32 integer
		// since double has 52-bits of mantissa. Then subtract 2^52 in floating
		// point leaving just our i32 integers in double format.
		let zExtIn = dag.GetNode(ISD.ZERO_EXTEND, loc, MVT.v2i64, n0);
		let vBias = dag.GetConstantFP(APFloat(FloatKind.Double, APInt(64, 0x4330000000000000)), loc, MVT.v2f64);
		var or = dag.GetNode(ISD.OR, loc, MVT.v2i64, zExtIn, dag.GetBitcast(MVT.v2i64, vBias));
		or = dag.GetBitcast(MVT.v2f64, or);
		if (isStrict)
			return dag.GetNode(ISD.STRICT_FSUB, loc, EVT[?](MVT.v2f64, MVT.Other), SDValue[?](op[0], or, vBias));
		return dag.GetNode(ISD.FSUB, loc, MVT.v2f64, or, vBias);
	}

	static SDValue LowerUINTTOFPVXi32(SDValue op, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		let isStrict = op.mNode.IsStrictFPOpcode;
		var v = op.mNode[isStrict ? 1 : 0];
		let vecIntVT = v.SimpleType;
		if (subtarget.HasAVX512)
		{
			// With AVX512, but not VLX we need to widen to get a 512-bit result type.
			let type = op.mNode.GetSimpleType(0);
			// v8i32->v8f64 is legal with AVX512 so just return it.
			if (type == MVT.v8f64)
				return op;
			var wideVT = (type == MVT.v8f16) ? MVT.v16f16 : MVT.v16f32;
			var wideIntVT = MVT.v16i32;
			if (type == MVT.v4f64)
			{
				wideVT = MVT.v8f64;
				wideIntVT = MVT.v8i32;
			}
			// Need to concat with zero vector for strict fp to avoid spurious
			// exceptions.
			let tmp = isStrict ? dag.GetConstant(0, loc, wideIntVT) : dag.GetUndef(wideIntVT);
			v = dag.GetNode(ISD.INSERT_SUBVECTOR, loc, wideIntVT, tmp, v, dag.GetVectorIdxConstant(0, loc));
			SDValue res = default;
			SDValue chain = default;
			if (isStrict)
			{
				res = dag.GetNode(ISD.STRICT_UINT_TO_FP, loc, EVT[?](wideVT, MVT.Other), SDValue[?](op.mNode[0], v));
				chain = res.GetValue(1);
			}
			else
				res = dag.GetNode(ISD.UINT_TO_FP, loc, wideVT, v);
			res = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, res, dag.GetVectorIdxConstant(0, loc));
			if (isStrict)
				return dag.GetMergeValues(SDValue[?](res, chain), loc);
			return res;
		}
		if (subtarget.HasAVX && (vecIntVT == MVT.v4i32) && (op.mNode.GetSimpleType(0) == MVT.v4f64))
		{
			let zExtIn = dag.GetNode(ISD.ZERO_EXTEND, loc, MVT.v4i64, v);
			let bias = ConstantFP.Get(EVT(MVT.f64).GetType(dag.mContext), APFloat(FloatKind.Double, APInt(64, 0x4330000000000000)));
			let ptrVT = dag.mTLI.GetPointerTy(dag.mDataLayout);
			let cpIdx = dag.GetConstantPool(bias, ptrVT, 8);
			let tys = dag.GetVTList(MVT.v4f64, MVT.Other);
			SDValue[?] ops = .(dag.EntryNode, cpIdx);
			let vBias = dag.GetMemIntrinsicNode(X86ISD.VBROADCAST_LOAD, loc, tys, ops, MVT.f64, MachinePointerInfo.ConstantPool(dag.mMF), 8,
				.Load);
			var or = dag.GetNode(ISD.OR, loc, MVT.v4i64, zExtIn, dag.GetBitcast(MVT.v4i64, vBias));
			or = dag.GetBitcast(MVT.v4f64, or);
			if (isStrict)
				return dag.GetNode(ISD.STRICT_FSUB, loc, EVT[?](MVT.v4f64, MVT.Other), SDValue[?](op[0], or, vBias));
			return dag.GetNode(ISD.FSUB, loc, MVT.v4f64, or, vBias);
		}
		// The algorithm is the following:
		// #ifdef __SSE4_1__
		//     uint4 lo = _mm_blend_epi16( v, (uint4) 0x4b000000, 0xaa);
		//     uint4 hi = _mm_blend_epi16( _mm_srli_epi32(v,16),
		//                                 (uint4) 0x53000000, 0xaa);
		// #else
		//     uint4 lo = (v & (uint4) 0xffff) | (uint4) 0x4b000000;
		//     uint4 hi = (v >> 16) | (uint4) 0x53000000;
		// #endif
		//     float4 fhi = (float4) hi - (0x1.0p39f + 0x1.0p23f);
		//     return (float4) lo + fhi;
		let is128 = vecIntVT == MVT.v4i32;
		let vecFloatVT = is128 ? MVT.v4f32 : MVT.v8f32;
		// If we convert to something else than the supported type, e.g., to v4f64,
		// abort early.
		if (vecFloatVT != op.mNode.GetSimpleType(0))
			return default;
		// In the #idef/#else code, we have in common:
		// - The vector of constants:
		// -- 0x4b000000
		// -- 0x53000000
		// - A shift:
		// -- v >> 16
		// Create the splat vector for 0x4b000000.
		let vecCstLow = dag.GetConstant(0x4b000000, loc, vecIntVT);
		// Create the splat vector for 0x53000000.
		let vecCstHigh = dag.GetConstant(0x53000000, loc, vecIntVT);
		// Create the right shift.
		let vecCstShift = dag.GetConstant(16, loc, vecIntVT);
		let highShift = dag.GetNode(ISD.SRL, loc, vecIntVT, v, vecCstShift);
		SDValue low = default;
		SDValue high = default;
		if (subtarget.HasSSE41)
		{
			let vecI16VT = is128 ? MVT.v8i16 : MVT.v16i16;
			//     uint4 lo = _mm_blend_epi16( v, (uint4) 0x4b000000, 0xaa);
			let vecCstLowBitcast = dag.GetBitcast(vecI16VT, vecCstLow);
			let vecBitcast = dag.GetBitcast(vecI16VT, v);
			// Low will be bitcasted right away, so do not bother bitcasting back to its
			// original type.
			low = dag.GetNode(X86ISD.BLENDI, loc, vecI16VT, vecBitcast, vecCstLowBitcast, dag.GetTargetConstant(0xaa, loc, MVT.i8));
			//     uint4 hi = _mm_blend_epi16( _mm_srli_epi32(v,16),
			//                                 (uint4) 0x53000000, 0xaa);
			let vecCstHighBitcast = dag.GetBitcast(vecI16VT, vecCstHigh);
			let vecShiftBitcast = dag.GetBitcast(vecI16VT, highShift);
			// High will be bitcasted right away, so do not bother bitcasting back to
			// its original type.
			high = dag.GetNode(X86ISD.BLENDI, loc, vecI16VT, vecShiftBitcast, vecCstHighBitcast, dag.GetTargetConstant(0xaa, loc, MVT.i8));
		}
		else
		{
			let vecCstMask = dag.GetConstant(0xffff, loc, vecIntVT);
			//     uint4 lo = (v & (uint4) 0xffff) | (uint4) 0x4b000000;
			let lowAnd = dag.GetNode(ISD.AND, loc, vecIntVT, v, vecCstMask);
			low = dag.GetNode(ISD.OR, loc, vecIntVT, lowAnd, vecCstLow);
			//     uint4 hi = (v >> 16) | (uint4) 0x53000000;
			high = dag.GetNode(ISD.OR, loc, vecIntVT, highShift, vecCstHigh);
		}
		// Create the vector constant for (0x1.0p39f + 0x1.0p23f).
		let vecCstFSub = dag.GetConstantFP(APFloat(FloatKind.Single, APInt(32, 0x53000080)), loc, vecFloatVT);
		//     float4 fhi = (float4) hi - (0x1.0p39f + 0x1.0p23f);
		// NOTE: By using fsub of a positive constant instead of fadd of a negative
		// constant, we avoid reassociation in MachineCombiner when reassoc is
		// enabled. See PR24512.
		let highBitcast = dag.GetBitcast(vecFloatVT, high);
		// TODO: Are there any fast-math-flags to propagate here?
		//     (float4) lo;
		let lowBitcast = dag.GetBitcast(vecFloatVT, low);
		//     return (float4) lo + fhi;
		if (isStrict)
		{
			let fHigh = dag.GetNode(ISD.STRICT_FSUB, loc, EVT[?](vecFloatVT, MVT.Other), SDValue[?](op[0], highBitcast, vecCstFSub));
			return dag.GetNode(ISD.STRICT_FADD, loc, EVT[?](vecFloatVT, MVT.Other), SDValue[?](fHigh.GetValue(1), lowBitcast, fHigh));
		}
		let fHigh = dag.GetNode(ISD.FSUB, loc, vecFloatVT, highBitcast, vecCstFSub);
		return dag.GetNode(ISD.FADD, loc, vecFloatVT, lowBitcast, fHigh);
	}

	static SDValue LowerUINTTOFPVec(SDValue op, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		int opNo = op.mNode.IsStrictFPOpcode ? 1 : 0;
		let n0 = op[opNo];
		let srcVT = n0.SimpleType;
		switch (srcVT)
		{
		case MVT.v2i32:
			return LowerUINTTOFPV2i32(op, loc, dag, subtarget);
		case MVT.v4i32, MVT.v8i32:
			return LowerUINTTOFPVXi32(op, loc, dag, subtarget);
		case MVT.v2i64, MVT.v4i64:
			return LowerINTTOFPVXi64(op, loc, dag, subtarget);
		default:
			Runtime.FatalError("Custom UINT_TO_FP is not supported!");
		}
	}

	SDValue LowerUINTTOFP(SDValue op, SelectionDAG dag)
	{
		let isStrict = op.mNode.IsStrictFPOpcode;
		int opNo = isStrict ? 1 : 0;
		var src = op[opNo];
		SDLoc loc = op;
		let ptrVT = GetPointerTy(dag.mDataLayout);
		let srcVT = src.SimpleType;
		let dstVT = op.mNode.GetSimpleType(0);
		var chain = isStrict ? op[0] : dag.EntryNode;
		// Bail out when we don't have native conversion instructions.
		if (dstVT == MVT.f128)
			return default;
		if (IsSoftF16(dstVT, mSubtarget))
			return PromoteXINTTOFP(op, loc, dag);
		else if (IsLegalConversion(srcVT, dstVT, false, mSubtarget))
			return op;
		if (dstVT.IsVector)
			return LowerUINTTOFPVec(op, loc, dag, mSubtarget);
		if (mSubtarget.IsTargetWin64 && (srcVT == MVT.i128))
			CodeGenError.Fatal("conversion of i128 for Windows");
		let extract = VectorizeExtractedCast(op, loc, dag, mSubtarget);
		if (extract.IsValid)
			return extract;
		if (mSubtarget.HasAVX512 && IsScalarFPTypeInSSEReg(dstVT) && ((srcVT == MVT.i32) || ((srcVT == MVT.i64) && mSubtarget.Is64Bit)))
		{
			// Conversions from unsigned i32 to f32/f64 are legal,
			// using VCVTUSI2SS/SD.  Same for i64 in 64-bit mode.
			return op;
		}
		// Promote i32 to i64 and use a signed conversion on 64-bit targets.
		if ((srcVT == MVT.i32) && mSubtarget.Is64Bit)
		{
			src = dag.GetNode(ISD.ZERO_EXTEND, loc, MVT.i64, src);
			if (isStrict)
				return dag.GetNode(ISD.STRICT_SINT_TO_FP, loc, EVT[?](dstVT, MVT.Other), SDValue[?](chain, src));
			return dag.GetNode(ISD.SINT_TO_FP, loc, dstVT, src);
		}
		let v = LowerI64IntToFPAVX512DQ(op, loc, dag, mSubtarget);
		if (v.IsValid)
			return v;
		let v = LowerI64IntToFP16(op, loc, dag, mSubtarget);
		if (v.IsValid)
			return v;
		// The transform for i64->f64 isn't correct for 0 when rounding to negative
		// infinity. It produces -0.0, so disable under strictfp.
		if ((srcVT == MVT.i64) && (dstVT == MVT.f64) && mSubtarget.HasSSE2 && !isStrict)
			return LowerUINTTOFPI64(op, loc, dag, mSubtarget);
		// The transform for i32->f64/f32 isn't correct for 0 when rounding to
		// negative infinity. So disable under strictfp. Using FILD instead.
		if ((srcVT == MVT.i32) && mSubtarget.HasSSE2 && (dstVT != MVT.f80) && !isStrict)
			return LowerUINTTOFPI32(op, loc, dag, mSubtarget);
		if (mSubtarget.Is64Bit && (srcVT == MVT.i64) && ((dstVT == MVT.f32) || (dstVT == MVT.f64)))
			return default;
		// Make a 64-bit buffer, and use it to build an FILD.
		var stackSlot = dag.CreateStackTemporary(MVT.i64, 8);
		let ssfi = ((FrameIndexSDNode)stackSlot.mNode).mIndex;
		let slotAlign = 8;
		let mpi = MachinePointerInfo.FixedStack(dag.mMF, ssfi);
		if (srcVT == MVT.i32)
		{
			let offsetSlot = dag.GetMemBasePlusOffset(stackSlot, 4, loc);
			let store1 = dag.GetStore(chain, loc, src, stackSlot, mpi, slotAlign);
			let store2 = dag.GetStore(store1, loc, dag.GetConstant(0, loc, MVT.i32), offsetSlot, mpi.WithOffset(4), slotAlign);
			let tmp = BuildFILD(dstVT, MVT.i64, loc, store2, stackSlot, mpi, slotAlign, dag);
			if (isStrict)
				return dag.GetMergeValues(SDValue[?](tmp.0, tmp.1), loc);
			return tmp.0;
		}
		var valueToStore = src;
		if (IsScalarFPTypeInSSEReg(op.Type) && !mSubtarget.Is64Bit)
		{
			// Bitcasting to f64 here allows us to do a single 64-bit store from
			// an SSE register, avoiding the store forwarding penalty that would come
			// with two 32-bit stores.
			valueToStore = dag.GetBitcast(MVT.f64, valueToStore);
		}
		let store = dag.GetStore(chain, loc, valueToStore, stackSlot, mpi, slotAlign);
		// For i64 source, we need to add the appropriate power of 2 if the input
		// was negative. We must be careful to do the computation in x87 extended
		// precision, not in SSE.
		let tys = dag.GetVTList(MVT.f80, MVT.Other);
		SDValue[?] ops = .(store, stackSlot);
		let fild = dag.GetMemIntrinsicNode(X86ISD.FILD, loc, tys, ops, MVT.i64, mpi, slotAlign, .Load);
		chain = fild.GetValue(1);
		// Check whether the sign bit is set.
		let signSet = dag.GetSetCC(loc, GetSetCCResultType(dag.mDataLayout, MVT.i64), op[opNo], dag.GetConstant(0, loc, MVT.i64), CondCode.SETLT);
		// Build a 64 bit pair (FF, 0) in the constant pool, with FF in the hi bits.
		let ff = APInt(64, 0x5F80000000000000);
		var fudgePtr = dag.GetConstantPool(ConstantInt.Get(dag.mContext, ff), ptrVT);
		let cpAlignment = ((ConstantPoolSDNode)fudgePtr.mNode).mAlign;
		// Get a pointer to FF if the sign bit was set, or to 0 otherwise.
		let zero = dag.GetIntPtrConstant(0, loc);
		let four = dag.GetIntPtrConstant(4, loc);
		let offset = dag.GetSelect(loc, zero.Type, signSet, four, zero);
		fudgePtr = dag.GetNode(ISD.ADD, loc, ptrVT, fudgePtr, offset);
		// Load the value out, extending it from f32 to f80.
		let fudge = dag.GetExtLoad(LoadExtType.ExtLoad, loc, MVT.f80, chain, fudgePtr, MachinePointerInfo.ConstantPool(dag.mMF), MVT.f32, cpAlignment);
		chain = fudge.GetValue(1);
		// Extend everything to 80 bits to force it to be done on x87.
		// TODO: Are there any fast-math-flags to propagate here?
		if (isStrict)
		{
			int32 opc = ISD.STRICT_FADD;
			// Windows needs the precision control changed to 80bits around this add.
			if (mSubtarget.IsOSWindows && (dstVT == MVT.f32))
				opc = X86ISD.STRICT_FP80_ADD;
			let add = dag.GetNode(opc, loc, EVT[?](MVT.f80, MVT.Other), SDValue[?](chain, fild, fudge));
			// STRICT_FP_ROUND can't handle equal types.
			if (dstVT == MVT.f80)
				return add;
			return dag.GetNode(ISD.STRICT_FP_ROUND, loc, EVT[?](dstVT, MVT.Other), SDValue[?](add.GetValue(1), add, dag.GetIntPtrConstant(0, loc, true)));
		}
		int32 opc = ISD.FADD;
		// Windows needs the precision control changed to 80bits around this add.
		if (mSubtarget.IsOSWindows && (dstVT == MVT.f32))
			opc = X86ISD.FP80_ADD;
		let add = dag.GetNode(opc, loc, MVT.f80, fild, fudge);
		return dag.GetNode(ISD.FP_ROUND, loc, dstVT, add, dag.GetIntPtrConstant(0, loc, true));
	}
}
