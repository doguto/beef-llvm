// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/LegalizeFloatTypes.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Analysis;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension DAGTypeLegalizer
{
	/// GetFPLibCall - Return the right libcall for the given floating point type.
	/// FIXME: This is a local version of RTLIB::getFPLibCall that should be
	///        refactored away (see RTLIB::getPOWI for an example).
	public static RTLIB GetFPLibCall(EVT type, RTLIB callF32, RTLIB callF64, RTLIB callF80, RTLIB callF128, RTLIB callPPCF128) => (type == MVT.f32) ?
		callF32 : ((type == MVT.f64) ? callF64 : ((type == MVT.f80) ? callF80 : ((type == MVT.f128) ? callF128 : ((type == MVT.ppcf128) ?
		callPPCF128 : RTLIB.UNKNOWN_LIBCALL))));

	///  Convert Float Results to Integer
	void SoftenFloatResult(SDNode n, int resNo)
	{
		SDValue r = default;
		switch (n.mOpcode)
		{
		case ISD.EXTRACT_ELEMENT:
			r = SoftenFloatResEXTRACTELEMENT(n);
		case ISD.ARITH_FENCE:
			r = SoftenFloatResARITHFENCE(n);
		case ISD.MERGE_VALUES:
			r = SoftenFloatResMERGEVALUES(n, resNo);
		case ISD.BITCAST:
			r = SoftenFloatResBITCAST(n);
		case ISD.BUILD_PAIR:
			r = SoftenFloatResBUILDPAIR(n);
		case ISD.ConstantFP:
			r = SoftenFloatResConstantFP(n);
		case ISD.EXTRACT_VECTOR_ELT:
			r = SoftenFloatResEXTRACTVECTORELT(n, resNo);
		case ISD.FABS:
			r = SoftenFloatResFABS(n);
		case ISD.FCANONICALIZE:
			r = SoftenFloatResFCANONICALIZE(n);
		case ISD.STRICT_FMINNUM, ISD.FMINNUM:
			r = SoftenFloatResFMINNUM(n);
		case ISD.STRICT_FMAXNUM, ISD.FMAXNUM:
			r = SoftenFloatResFMAXNUM(n);
		case ISD.FMINIMUMNUM:
			r = SoftenFloatResFMINIMUMNUM(n);
		case ISD.FMAXIMUMNUM:
			r = SoftenFloatResFMAXIMUMNUM(n);
		case ISD.FMINIMUM:
			r = SoftenFloatResFMINIMUM(n);
		case ISD.FMAXIMUM:
			r = SoftenFloatResFMAXIMUM(n);
		case ISD.STRICT_FADD, ISD.FADD:
			r = SoftenFloatResFADD(n);
		case ISD.STRICT_FACOS, ISD.FACOS:
			r = SoftenFloatResFACOS(n);
		case ISD.STRICT_FASIN, ISD.FASIN:
			r = SoftenFloatResFASIN(n);
		case ISD.STRICT_FATAN, ISD.FATAN:
			r = SoftenFloatResFATAN(n);
		case ISD.STRICT_FATAN2, ISD.FATAN2:
			r = SoftenFloatResFATAN2(n);
		case ISD.FCBRT:
			r = SoftenFloatResFCBRT(n);
		case ISD.STRICT_FCEIL, ISD.FCEIL:
			r = SoftenFloatResFCEIL(n);
		case ISD.FCOPYSIGN:
			r = SoftenFloatResFCOPYSIGN(n);
		case ISD.STRICT_FCOS, ISD.FCOS:
			r = SoftenFloatResFCOS(n);
		case ISD.STRICT_FCOSH, ISD.FCOSH:
			r = SoftenFloatResFCOSH(n);
		case ISD.STRICT_FDIV, ISD.FDIV:
			r = SoftenFloatResFDIV(n);
		case ISD.STRICT_FEXP, ISD.FEXP:
			r = SoftenFloatResFEXP(n);
		case ISD.STRICT_FEXP2, ISD.FEXP2:
			r = SoftenFloatResFEXP2(n);
		case ISD.FEXP10:
			r = SoftenFloatResFEXP10(n);
		case ISD.STRICT_FFLOOR, ISD.FFLOOR:
			r = SoftenFloatResFFLOOR(n);
		case ISD.STRICT_FLOG, ISD.FLOG:
			r = SoftenFloatResFLOG(n);
		case ISD.STRICT_FLOG2, ISD.FLOG2:
			r = SoftenFloatResFLOG2(n);
		case ISD.STRICT_FLOG10, ISD.FLOG10:
			r = SoftenFloatResFLOG10(n);
		case ISD.STRICT_FMA, ISD.FMA:
			r = SoftenFloatResFMA(n);
		case ISD.STRICT_FMUL, ISD.FMUL:
			r = SoftenFloatResFMUL(n);
		case ISD.STRICT_FNEARBYINT, ISD.FNEARBYINT:
			r = SoftenFloatResFNEARBYINT(n);
		case ISD.FNEG:
			r = SoftenFloatResFNEG(n);
		case ISD.STRICT_FP_EXTEND, ISD.FP_EXTEND:
			r = SoftenFloatResFPEXTEND(n);
		case ISD.STRICT_FP_ROUND, ISD.FP_ROUND:
			r = SoftenFloatResFPROUND(n);
		case ISD.FP16_TO_FP:
			r = SoftenFloatResFP16TOFP(n);
		case ISD.BF16_TO_FP:
			r = SoftenFloatResBF16TOFP(n);
		case ISD.STRICT_FPOW, ISD.FPOW:
			r = SoftenFloatResFPOW(n);
		case ISD.STRICT_FPOWI, ISD.FPOWI, ISD.FLDEXP, ISD.STRICT_FLDEXP:
			r = SoftenFloatResExpOp(n);
		case ISD.FFREXP:
			r = SoftenFloatResFFREXP(n);
		case ISD.FSINCOS:
			r = SoftenFloatResFSINCOS(n);
		case ISD.FMODF:
			r = SoftenFloatResFMODF(n);
		case ISD.STRICT_FREM, ISD.FREM:
			r = SoftenFloatResFREM(n);
		case ISD.STRICT_FRINT, ISD.FRINT:
			r = SoftenFloatResFRINT(n);
		case ISD.STRICT_FROUND, ISD.FROUND:
			r = SoftenFloatResFROUND(n);
		case ISD.STRICT_FROUNDEVEN, ISD.FROUNDEVEN:
			r = SoftenFloatResFROUNDEVEN(n);
		case ISD.STRICT_FSIN, ISD.FSIN:
			r = SoftenFloatResFSIN(n);
		case ISD.STRICT_FSINH, ISD.FSINH:
			r = SoftenFloatResFSINH(n);
		case ISD.STRICT_FSQRT, ISD.FSQRT:
			r = SoftenFloatResFSQRT(n);
		case ISD.STRICT_FSUB, ISD.FSUB:
			r = SoftenFloatResFSUB(n);
		case ISD.STRICT_FTAN, ISD.FTAN:
			r = SoftenFloatResFTAN(n);
		case ISD.STRICT_FTANH, ISD.FTANH:
			r = SoftenFloatResFTANH(n);
		case ISD.STRICT_FTRUNC, ISD.FTRUNC:
			r = SoftenFloatResFTRUNC(n);
		case ISD.LOAD:
			r = SoftenFloatResLOAD(n);
		case ISD.ATOMIC_LOAD:
			r = SoftenFloatResATOMICLOAD(n);
		case ISD.ATOMIC_SWAP:
			r = BitcastToIntATOMICSWAP(n);
		case ISD.SELECT:
			r = SoftenFloatResSELECT(n);
		case ISD.SELECT_CC:
			r = SoftenFloatResSELECTCC(n);
		case ISD.FREEZE:
			r = SoftenFloatResFREEZE(n);
		case ISD.STRICT_SINT_TO_FP, ISD.STRICT_UINT_TO_FP, ISD.SINT_TO_FP, ISD.UINT_TO_FP:
			r = SoftenFloatResXINTTOFP(n);
		case ISD.POISON, ISD.UNDEF:
			r = SoftenFloatResUNDEF(n);
		case ISD.VAARG:
			r = SoftenFloatResVAARG(n);
		case ISD.AssertNoFPClass:
			r = GetSoftenedFloat(n[0]);
		case ISD.VECREDUCE_FADD, ISD.VECREDUCE_FMUL, ISD.VECREDUCE_FMIN, ISD.VECREDUCE_FMAX, ISD.VECREDUCE_FMAXIMUM, ISD.VECREDUCE_FMINIMUM:
			r = SoftenFloatResVECREDUCE(n);
		case ISD.VECREDUCE_SEQ_FADD, ISD.VECREDUCE_SEQ_FMUL:
			r = SoftenFloatResVECREDUCESEQ(n);
		// clang-format off
		default:
			CodeGenError.Fatal("Do not know how to soften the result of this operator!");
		// clang-format on
		}
		// If R is null, the sub-method took care of registering the result.
		if (r.mNode != null)
			SetSoftenedFloat(SDValue(n, resNo), r);
	}

	SDValue SoftenFloatResUnary(SDNode n, RTLIB lc)
	{
		let isStrict = n.IsStrictFPOpcode;
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		int offset = isStrict ? 1 : 0;
		let op = GetSoftenedFloat(n[0 + offset]);
		let chain = isStrict ? n[0] : SDValue();
		MakeLibCallOptions callOptions = default;
		let opVT = n[0 + offset].Type;
		EVT[?] softTypes = .(opVT);
		callOptions.SetTypesBeforeSoften(softTypes, n.GetType(0));
		let tmp = mTLI.MakeLibCall(mDAG, lc, nvt, op, callOptions, n, chain);
		if (isStrict)
			ReplaceValueWith(SDValue(n, 1), tmp.chain);
		return tmp.result;
	}

	SDValue SoftenFloatResBinary(SDNode n, RTLIB lc)
	{
		let isStrict = n.IsStrictFPOpcode;
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		int offset = isStrict ? 1 : 0;
		SDValue[?] ops = .(GetSoftenedFloat(n[0 + offset]), GetSoftenedFloat(n[1 + offset]));
		let chain = isStrict ? n[0] : SDValue();
		MakeLibCallOptions callOptions = default;
		EVT[?] opsVT = .(n[0 + offset].Type, n[1 + offset].Type);
		callOptions.SetTypesBeforeSoften(opsVT, n.GetType(0));
		let tmp = mTLI.MakeLibCall(mDAG, lc, nvt, ops, callOptions, n, chain);
		if (isStrict)
			ReplaceValueWith(SDValue(n, 1), tmp.chain);
		return tmp.result;
	}

	SDValue SoftenFloatResBITCAST(SDNode n) => BitConvertToInteger(n[0]);

	SDValue SoftenFloatResFREEZE(SDNode n)
	{
		let ty = mTLI.GetTypeToTransformTo(n.GetType(0));
		return mDAG.GetNode(ISD.FREEZE, n, ty, GetSoftenedFloat(n[0]));
	}

	SDValue SoftenFloatResARITHFENCE(SDNode n)
	{
		let ty = mTLI.GetTypeToTransformTo(n.GetType(0));
		let newFence = mDAG.GetNode(ISD.ARITH_FENCE, n, ty, GetSoftenedFloat(n[0]));
		return newFence;
	}

	SDValue SoftenFloatResMERGEVALUES(SDNode n, int resNo)
	{
		let op = DisintegrateMERGEVALUES(n, resNo);
		return BitConvertToInteger(op);
	}

	SDValue SoftenFloatResBUILDPAIR(SDNode n) => mDAG.GetNode(ISD.BUILD_PAIR, n, mTLI.GetTypeToTransformTo(n.GetType(0)),
		BitConvertToInteger(n[0]), BitConvertToInteger(n[1]));

	SDValue SoftenFloatResConstantFP(SDNode n)
	{
		let cn = (ConstantFPSDNode)n;
		// In ppcf128, the high 64 bits are always first in memory regardless
		// of Endianness. LLVM's APFloat representation is not Endian sensitive,
		// and so always converts into a 128-bit APInt in a non-Endian-sensitive
		// way. However, APInt's are serialized in an Endian-sensitive fashion,
		// so on big-Endian targets, the two doubles are output in the wrong
		// order. Fix this by manually flipping the order of the high 64 bits
		// and the low 64 bits here.
		if (mDAG.mDataLayout.mBigEndian && (cn.GetType(0).Simple == MVT.ppcf128))
		{
			let val = cn.APFValue.mBits.RotL(64);
			return mDAG.GetConstant(val, cn, mTLI.GetTypeToTransformTo(cn.GetType(0)));
		}
		else
			return mDAG.GetConstant(cn.APFValue.mBits, cn, mTLI.GetTypeToTransformTo(cn.GetType(0)));
	}

	SDValue SoftenFloatResEXTRACTELEMENT(SDNode n)
	{
		let src = n[0];
		return mDAG.GetNode(ISD.EXTRACT_ELEMENT, n, n.GetType(0).ChangeTypeToInteger(), mDAG.GetBitcast(MVT.i128, src), n[1]);
	}

	SDValue SoftenFloatResEXTRACTVECTORELT(SDNode n, int resNo)
	{
		let newOp = BitConvertVectorToIntegerVector(n[0]);
		return mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, n, newOp.Type.Scalar, newOp, n[1]);
	}

	SDValue SoftenFloatResFABS(SDNode n)
	{
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		int size = nvt.Bits;
		// Mask = ~(1 << (Size-1))
		var api = APInt.AllOnes(size);
		api.ClearBit(size - 1);
		let mask = mDAG.GetConstant(api, n, nvt);
		let op = GetSoftenedFloat(n[0]);
		return mDAG.GetNode(ISD.AND, n, nvt, op, mask);
	}

	SDValue SoftenFloatResFCANONICALIZE(SDNode n)
	{
		SDLoc loc = n;
		// This implements llvm.canonicalize.f* by multiplication with 1.0, as
		// suggested in
		// https://llvm.org/docs/LangRef.html#llvm-canonicalize-intrinsic.
		// It uses strict_fp operations even outside a strict_fp context in order
		// to guarantee that the canonicalization is not optimized away by later
		// passes. The result chain introduced by that is intentionally ignored
		// since no ordering requirement is intended here.
		// Create strict multiplication by 1.0.
		let operand = n[0];
		let type = operand.Type;
		let one = mDAG.GetConstantFP(1.0, loc, type);
		let chain = mDAG.EntryNode;
		// Propagate existing flags on canonicalize, and additionally set
		// NoFPExcept.
		var canonicalizeFlags = n.mFlags;
		canonicalizeFlags = canonicalizeFlags.With(.NoFPExcept, true);
		let mul = mDAG.GetNode(ISD.STRICT_FMUL, loc, mDAG.GetVTList(type, MVT.Other), SDValue[?](chain, operand, one), canonicalizeFlags);
		return BitConvertToInteger(mul);
	}

	SDValue SoftenFloatResFMINNUM(SDNode n)
	{
		let selCC = mTLI.CreateSelectForFMINNUMFMAXNUM(n, mDAG);
		if (selCC.IsValid)
			return SoftenFloatResSELECTCC(selCC.mNode);
		return SoftenFloatResBinary(n, GetFPLibCall(n.GetType(0), RTLIB.FMIN_F32, RTLIB.FMIN_F64, RTLIB.FMIN_F80, RTLIB.FMIN_F128, RTLIB.FMIN_PPCF128));
	}

	SDValue SoftenFloatResFMAXNUM(SDNode n)
	{
		let selCC = mTLI.CreateSelectForFMINNUMFMAXNUM(n, mDAG);
		if (selCC.IsValid)
			return SoftenFloatResSELECTCC(selCC.mNode);
		return SoftenFloatResBinary(n, GetFPLibCall(n.GetType(0), RTLIB.FMAX_F32, RTLIB.FMAX_F64, RTLIB.FMAX_F80, RTLIB.FMAX_F128, RTLIB.FMAX_PPCF128));
	}

	SDValue SoftenFloatResFMINIMUMNUM(SDNode n) => SoftenFloatResBinary(n, GetFPLibCall(n.GetType(0), RTLIB.FMINIMUM_NUM_F32, RTLIB.FMINIMUM_NUM_F64,
		RTLIB.FMINIMUM_NUM_F80, RTLIB.FMINIMUM_NUM_F128, RTLIB.FMINIMUM_NUM_PPCF128));

	SDValue SoftenFloatResFMAXIMUMNUM(SDNode n) => SoftenFloatResBinary(n, GetFPLibCall(n.GetType(0), RTLIB.FMAXIMUM_NUM_F32, RTLIB.FMAXIMUM_NUM_F64,
		RTLIB.FMAXIMUM_NUM_F80, RTLIB.FMAXIMUM_NUM_F128, RTLIB.FMAXIMUM_NUM_PPCF128));

	SDValue SoftenFloatResFMINIMUM(SDNode n) => SoftenFloatResBinary(n, GetFPLibCall(n.GetType(0), RTLIB.FMINIMUM_F32, RTLIB.FMINIMUM_F64, RTLIB.FMINIMUM_F80,
		RTLIB.FMINIMUM_F128, RTLIB.FMINIMUM_PPCF128));

	SDValue SoftenFloatResFMAXIMUM(SDNode n) => SoftenFloatResBinary(n, GetFPLibCall(n.GetType(0), RTLIB.FMAXIMUM_F32, RTLIB.FMAXIMUM_F64, RTLIB.FMAXIMUM_F80,
		RTLIB.FMAXIMUM_F128, RTLIB.FMAXIMUM_PPCF128));

	SDValue SoftenFloatResFADD(SDNode n) => SoftenFloatResBinary(n, GetFPLibCall(n.GetType(0), RTLIB.ADD_F32, RTLIB.ADD_F64, RTLIB.ADD_F80, RTLIB.ADD_F128,
		RTLIB.ADD_PPCF128));

	SDValue SoftenFloatResFACOS(SDNode n) => SoftenFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.ACOS_F32, RTLIB.ACOS_F64, RTLIB.ACOS_F80, RTLIB.ACOS_F128,
		RTLIB.ACOS_PPCF128));

	SDValue SoftenFloatResFASIN(SDNode n) => SoftenFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.ASIN_F32, RTLIB.ASIN_F64, RTLIB.ASIN_F80, RTLIB.ASIN_F128,
		RTLIB.ASIN_PPCF128));

	SDValue SoftenFloatResFATAN(SDNode n) => SoftenFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.ATAN_F32, RTLIB.ATAN_F64, RTLIB.ATAN_F80, RTLIB.ATAN_F128,
		RTLIB.ATAN_PPCF128));

	SDValue SoftenFloatResFATAN2(SDNode n) => SoftenFloatResBinary(n, GetFPLibCall(n.GetType(0), RTLIB.ATAN2_F32, RTLIB.ATAN2_F64, RTLIB.ATAN2_F80,
		RTLIB.ATAN2_F128, RTLIB.ATAN2_PPCF128));

	SDValue SoftenFloatResFCBRT(SDNode n) => SoftenFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.CBRT_F32, RTLIB.CBRT_F64, RTLIB.CBRT_F80, RTLIB.CBRT_F128,
		RTLIB.CBRT_PPCF128));

	SDValue SoftenFloatResFCEIL(SDNode n) => SoftenFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.CEIL_F32, RTLIB.CEIL_F64, RTLIB.CEIL_F80, RTLIB.CEIL_F128,
		RTLIB.CEIL_PPCF128));

	SDValue SoftenFloatResFCOPYSIGN(SDNode n)
	{
		var lhs = GetSoftenedFloat(n[0]);
		let rhs = BitConvertToInteger(n[1]);
		SDLoc loc = n;
		let lvt = lhs.Type;
		let rvt = rhs.Type;
		int lSize = lvt.Bits;
		int rSize = rvt.Bits;
		// First get the sign bit of second operand.
		var signBit = mDAG.GetNode(ISD.SHL, loc, rvt, mDAG.GetConstant(1, loc, rvt), mDAG.GetConstant((uint64)(rSize - 1), loc, mTLI.GetShiftAmountTy(rvt,
			mDAG.mDataLayout)));
		signBit = mDAG.GetNode(ISD.AND, loc, rvt, rhs, signBit);
		// Shift right or sign-extend it if the two operands have different types.
		int sizeDiff = rvt.Bits - lvt.Bits;
		if (sizeDiff > 0)
		{
			signBit = mDAG.GetNode(ISD.SRL, loc, rvt, signBit, mDAG.GetConstant((uint64)sizeDiff, loc, mTLI.GetShiftAmountTy(signBit.Type, mDAG.mDataLayout)));
			signBit = mDAG.GetNode(ISD.TRUNCATE, loc, lvt, signBit);
		}
		else if (sizeDiff < 0)
		{
			signBit = mDAG.GetNode(ISD.ANY_EXTEND, loc, lvt, signBit);
			signBit = mDAG.GetNode(ISD.SHL, loc, lvt, signBit, mDAG.GetConstant((uint64)-sizeDiff, loc, mTLI.GetShiftAmountTy(signBit.Type, mDAG.mDataLayout)));
		}
		// Clear the sign bit of the first operand.
		var mask = mDAG.GetNode(ISD.SHL, loc, lvt, mDAG.GetConstant(1, loc, lvt), mDAG.GetConstant((uint64)(lSize - 1), loc, mTLI.GetShiftAmountTy(lvt,
			mDAG.mDataLayout)));
		mask = mDAG.GetNode(ISD.SUB, loc, lvt, mask, mDAG.GetConstant(1, loc, lvt));
		lhs = mDAG.GetNode(ISD.AND, loc, lvt, lhs, mask);
		// Or the value with the sign bit.
		return mDAG.GetNode(ISD.OR, loc, lvt, lhs, signBit);
	}

	SDValue SoftenFloatResFCOS(SDNode n) => SoftenFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.COS_F32, RTLIB.COS_F64, RTLIB.COS_F80, RTLIB.COS_F128,
		RTLIB.COS_PPCF128));

	SDValue SoftenFloatResFCOSH(SDNode n) => SoftenFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.COSH_F32, RTLIB.COSH_F64, RTLIB.COSH_F80, RTLIB.COSH_F128,
		RTLIB.COSH_PPCF128));

	SDValue SoftenFloatResFDIV(SDNode n) => SoftenFloatResBinary(n, GetFPLibCall(n.GetType(0), RTLIB.DIV_F32, RTLIB.DIV_F64, RTLIB.DIV_F80, RTLIB.DIV_F128,
		RTLIB.DIV_PPCF128));

	SDValue SoftenFloatResFEXP(SDNode n) => SoftenFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.EXP_F32, RTLIB.EXP_F64, RTLIB.EXP_F80, RTLIB.EXP_F128,
		RTLIB.EXP_PPCF128));

	SDValue SoftenFloatResFEXP2(SDNode n) => SoftenFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.EXP2_F32, RTLIB.EXP2_F64, RTLIB.EXP2_F80, RTLIB.EXP2_F128,
		RTLIB.EXP2_PPCF128));

	SDValue SoftenFloatResFEXP10(SDNode n) => SoftenFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.EXP10_F32, RTLIB.EXP10_F64, RTLIB.EXP10_F80,
		RTLIB.EXP10_F128, RTLIB.EXP10_PPCF128));

	SDValue SoftenFloatResFFLOOR(SDNode n) => SoftenFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.FLOOR_F32, RTLIB.FLOOR_F64, RTLIB.FLOOR_F80,
		RTLIB.FLOOR_F128, RTLIB.FLOOR_PPCF128));

	SDValue SoftenFloatResFLOG(SDNode n) => SoftenFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.LOG_F32, RTLIB.LOG_F64, RTLIB.LOG_F80, RTLIB.LOG_F128,
		RTLIB.LOG_PPCF128));

	SDValue SoftenFloatResFLOG2(SDNode n) => SoftenFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.LOG2_F32, RTLIB.LOG2_F64, RTLIB.LOG2_F80, RTLIB.LOG2_F128,
		RTLIB.LOG2_PPCF128));

	SDValue SoftenFloatResFLOG10(SDNode n) => SoftenFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.LOG10_F32, RTLIB.LOG10_F64, RTLIB.LOG10_F80,
		RTLIB.LOG10_F128, RTLIB.LOG10_PPCF128));

	SDValue SoftenFloatResFMA(SDNode n)
	{
		let isStrict = n.IsStrictFPOpcode;
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		int offset = isStrict ? 1 : 0;
		SDValue[?] ops = .(GetSoftenedFloat(n[0 + offset]), GetSoftenedFloat(n[1 + offset]), GetSoftenedFloat(n[2 + offset]));
		let chain = isStrict ? n[0] : SDValue();
		MakeLibCallOptions callOptions = default;
		EVT[?] opsVT = .(n[0 + offset].Type, n[1 + offset].Type, n[2 + offset].Type);
		callOptions.SetTypesBeforeSoften(opsVT, n.GetType(0));
		let tmp = mTLI.MakeLibCall(mDAG, GetFPLibCall(n.GetType(0), RTLIB.FMA_F32, RTLIB.FMA_F64, RTLIB.FMA_F80, RTLIB.FMA_F128, RTLIB.FMA_PPCF128), nvt, ops,
			callOptions, n, chain);
		if (isStrict)
			ReplaceValueWith(SDValue(n, 1), tmp.chain);
		return tmp.result;
	}

	SDValue SoftenFloatResFMUL(SDNode n) => SoftenFloatResBinary(n, GetFPLibCall(n.GetType(0), RTLIB.MUL_F32, RTLIB.MUL_F64, RTLIB.MUL_F80, RTLIB.MUL_F128,
		RTLIB.MUL_PPCF128));

	SDValue SoftenFloatResFNEARBYINT(SDNode n) => SoftenFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.NEARBYINT_F32, RTLIB.NEARBYINT_F64,
		RTLIB.NEARBYINT_F80, RTLIB.NEARBYINT_F128, RTLIB.NEARBYINT_PPCF128));

	SDValue SoftenFloatResFNEG(SDNode n)
	{
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		SDLoc loc = n;
		// Expand Y = FNEG(X) -> Y = X ^ sign mask
		let signMask = APInt.SignedMin(nvt.Bits);
		return mDAG.GetNode(ISD.XOR, loc, nvt, GetSoftenedFloat(n[0]), mDAG.GetConstant(signMask, loc, nvt));
	}

	SDValue SoftenFloatResFPEXTEND(SDNode n)
	{
		let isStrict = n.IsStrictFPOpcode;
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		var op = n[isStrict ? 1 : 0];
		var chain = isStrict ? n[0] : SDValue();
		if (GetTypeAction(op.Type) == .PromoteFloat)
		{
			op = GetPromotedFloat(op);
			// If the promotion did the FP_EXTEND to the destination type for us,
			// there's nothing left to do here.
			if (op.Type == n.GetType(0))
			{
				if (isStrict)
					ReplaceValueWith(SDValue(n, 1), chain);
				return BitConvertToInteger(op);
			}
		}
		// There's only a libcall for f16 -> f32 and shifting is only valid for bf16
		// -> f32, so proceed in two stages. Also, it's entirely possible for both
		// f16 and f32 to be legal, so use the fully hard-float FP_EXTEND rather
		// than FP16_TO_FP.
		if (((op.Type == MVT.f16) || (op.Type == MVT.bf16)) && (n.GetType(0) != MVT.f32))
		{
			if (isStrict)
			{
				op = mDAG.GetNode(ISD.STRICT_FP_EXTEND, n, mDAG.GetVTList(MVT.f32, MVT.Other), SDValue[?](chain, op));
				chain = op.GetValue(1);
			}
			else
				op = mDAG.GetNode(ISD.FP_EXTEND, n, MVT.f32, op);
		}
		if (op.Type == MVT.bf16)
		{
			// FIXME: Need ReplaceValueWith on chain in strict case
			return SoftenFloatResBF16TOFP(n);
		}
		let lc = RTLIB.GetFPExt(op.Type, n.GetType(0));
		MakeLibCallOptions callOptions = default;
		let opVT = (n[isStrict ? 1 : 0]).Type;
		EVT[?] softTypes = .(opVT);
		callOptions.SetTypesBeforeSoften(softTypes, n.GetType(0));
		let tmp = mTLI.MakeLibCall(mDAG, lc, nvt, op, callOptions, n, chain);
		if (isStrict)
			ReplaceValueWith(SDValue(n, 1), tmp.chain);
		return tmp.result;
	}

	/// FIXME: Should we just use 'normal' FP_EXTEND / FP_TRUNC instead of special
	/// nodes?
	SDValue SoftenFloatResFP16TOFP(SDNode n)
	{
		let midVT = mTLI.GetTypeToTransformTo(MVT.f32);
		let op = n[0];
		MakeLibCallOptions callOptions = default;
		EVT[?] opsVT = .(n[0].Type);
		callOptions.SetTypesBeforeSoften(opsVT, n.GetType(0));
		let res32 = mTLI.MakeLibCall(mDAG, RTLIB.FPEXT_F16_F32, midVT, op, callOptions, n).result;
		if (n.GetType(0) == MVT.f32)
			return res32;
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		let lc = RTLIB.GetFPExt(MVT.f32, n.GetType(0));
		return mTLI.MakeLibCall(mDAG, lc, nvt, res32, callOptions, n).result;
	}

	/// FIXME: Should we just use 'normal' FP_EXTEND / FP_TRUNC instead of special
	/// nodes?
	SDValue SoftenFloatResBF16TOFP(SDNode n)
	{
		let nvt = mTLI.GetTypeToTransformTo(MVT.f32);
		var op = n[0];
		SDLoc loc = n;
		op = mDAG.GetNode(ISD.ANY_EXTEND, loc, nvt, mDAG.GetNode(ISD.BITCAST, loc, MVT.i16, op));
		let res = mDAG.GetNode(ISD.SHL, loc, nvt, op, mDAG.GetShiftAmountConstant(16, nvt, loc));
		return res;
	}

	SDValue SoftenFloatResFPROUND(SDNode n)
	{
		let isStrict = n.IsStrictFPOpcode;
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		let op = n[isStrict ? 1 : 0];
		let chain = isStrict ? n[0] : SDValue();
		let lc = RTLIB.GetFPRound(op.Type, n.GetType(0));
		MakeLibCallOptions callOptions = default;
		let opVT = (n[isStrict ? 1 : 0]).Type;
		EVT[?] softTypes = .(opVT);
		callOptions.SetTypesBeforeSoften(softTypes, n.GetType(0));
		let tmp = mTLI.MakeLibCall(mDAG, lc, nvt, op, callOptions, n, chain);
		if (isStrict)
			ReplaceValueWith(SDValue(n, 1), tmp.chain);
		return tmp.result;
	}

	SDValue SoftenFloatResFPOW(SDNode n) => SoftenFloatResBinary(n, RTLIB.GetFP("POW", n.GetType(0)));

	SDValue SoftenFloatResExpOp(SDNode n)
	{
		let isStrict = n.IsStrictFPOpcode;
		int offset = isStrict ? 1 : 0;
		let isPowI = (n.mOpcode == ISD.FPOWI) || (n.mOpcode == ISD.STRICT_FPOWI);
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		let lc = isPowI ? RTLIB.GetFP("POWI", n.GetType(0)) : RTLIB.GetFP("LDEXP", n.GetType(0));
		if (!mTLI.HasLibcall(lc))
		{
			// Some targets don't have a powi libcall; use pow instead.
			// FIXME: Implement this if some target needs it.
			CodeGenError.Fatal("do not know how to soften fpowi to fpow");
			if (isStrict)
				ReplaceValueWith(SDValue(n, 1), n[0]);
			return mDAG.GetPoison(nvt);
		}
		if (mDAG.mLibInfo.IntSize != n[1 + offset].Type.Bits)
		{
			// If the exponent does not match with sizeof(int) a libcall to RTLIB::POWI
			// would use the wrong type for the argument.
			CodeGenError.Fatal("powi exponent does not match sizeof(int)");
			if (isStrict)
				ReplaceValueWith(SDValue(n, 1), n[0]);
			return mDAG.GetPoison(nvt);
		}
		SDValue[?] ops = .(GetSoftenedFloat(n[0 + offset]), n[1 + offset]);
		let chain = isStrict ? n[0] : SDValue();
		MakeLibCallOptions callOptions = default;
		EVT[?] opsVT = .(n[0 + offset].Type, n[1 + offset].Type);
		callOptions.SetTypesBeforeSoften(opsVT, n.GetType(0));
		let tmp = mTLI.MakeLibCall(mDAG, lc, nvt, ops, callOptions, n, chain);
		if (isStrict)
			ReplaceValueWith(SDValue(n, 1), tmp.chain);
		return tmp.result;
	}

	SDValue SoftenFloatResFFREXP(SDNode n)
	{
		let vt0 = n.GetType(0);
		let vt1 = n.GetType(1);
		let lc = RTLIB.GetFP("FREXP", vt0);
		let nvt0 = mTLI.GetTypeToTransformTo(vt0);
		SDLoc loc = n;
		if (mDAG.mLibInfo.IntSize != vt1.Bits)
		{
			// If the exponent does not match with sizeof(int) a libcall would use the
			// wrong type for the argument.
			// TODO: Should be able to handle mismatches.
			CodeGenError.Fatal("ffrexp exponent does not match sizeof(int)");
			let poisonExp = mDAG.GetPoison(vt1);
			ReplaceValueWith(SDValue(n, 1), poisonExp);
			return mDAG.GetMergeValues(SDValue[?](mDAG.GetPoison(nvt0), poisonExp), loc);
		}
		var stackSlot = mDAG.CreateStackTemporary(vt1);
		let pointerTy = mDAG.mContext.GetPointer();
		MakeLibCallOptions callOptions = default;
		SDValue[?] ops = .(GetSoftenedFloat(n[0]), stackSlot);
		EVT[?] opsVT = .(vt0, stackSlot.Type);
		IRType[?] callOpsTypeOverrides = .(null, pointerTy);
		// TODO: setTypeListBeforeSoften can't properly express multiple return types,
		// but we only really need to handle the 0th one for softening anyway.
		callOptions.SetTypesBeforeSoften(opsVT, vt0);
		callOptions.mOpsTypeOverrides = callOpsTypeOverrides;
		let (returnVal, chain) = mTLI.MakeLibCall(mDAG, lc, nvt0, ops, callOptions, loc, SDValue());
		let frameIdx = ((FrameIndexSDNode)stackSlot.mNode).mIndex;
		let ptrInfo = MachinePointerInfo.FixedStack(mDAG.mMF, frameIdx);
		let loadExp = mDAG.GetLoad(vt1, loc, chain, stackSlot, ptrInfo);
		ReplaceValueWith(SDValue(n, 1), loadExp);
		return returnVal;
	}

	bool SoftenFloatResUnaryWithTwoFPResults(SDNode n, RTLIB lc, int? callRetResNo = default)
	{
		let type = n.GetType(0);
		let lcImpl = lc;
		if (!mTLI.HasLibcall(lcImpl))
			return false;
		let nvt = mTLI.GetTypeToTransformTo(type);
		SDLoc loc = n;
		let ops = scope List<SDValue>()..Add(GetSoftenedFloat(n[0]));
		let opsVT = scope List<EVT>()..Add(type);
		let stackSlots = scope SDValue[n.NumValues];
		let callOpsTypeOverrides = scope List<IRType>()..Add(null);
		let pointerTy = mDAG.mContext.GetPointer();
		for (int resNum = 0; resNum < n.NumValues; resNum++)
		{
			if (resNum == callRetResNo)
				continue;
			let stackSlot = mDAG.CreateStackTemporary(nvt);
			ops.Add(stackSlot);
			opsVT.Add(stackSlot.Type);
			stackSlots[resNum] = stackSlot;
			callOpsTypeOverrides.Add(pointerTy);
		}
		MakeLibCallOptions callOptions = default;
		// TODO: setTypeListBeforeSoften can't properly express multiple return types,
		// but since both returns have the same type it should be okay.
		callOptions.SetTypesBeforeSoften(opsVT, type);
		callOptions.mOpsTypeOverrides = callOpsTypeOverrides;
		let (returnVal, chain) = mTLI.MakeLibCall(mDAG, lcImpl, nvt, ops, callOptions, loc, SDValue());
		SDValue CreateStackLoad(SDValue stackSlot)
		{
			var stackSlot;
			let frameIdx = ((FrameIndexSDNode)stackSlot.mNode).mIndex;
			let ptrInfo = MachinePointerInfo.FixedStack(mDAG.mMF, frameIdx);
			return mDAG.GetLoad(nvt, loc, chain, stackSlot, ptrInfo);
		}
		for (int resNum < n.NumValues)
		{
			let slackSlot = stackSlots[resNum];
			if (callRetResNo == resNum)
			{
				SetSoftenedFloat(SDValue(n, (int)resNum), returnVal);
				continue;
			}
			SetSoftenedFloat(SDValue(n, (int)resNum), CreateStackLoad(slackSlot));
		}
		return true;
	}

	SDValue SoftenFloatResFSINCOS(SDNode n)
	{
		let type = n.GetType(0);
		if (SoftenFloatResUnaryWithTwoFPResults(n, RTLIB.GetFP("SINCOS", type)))
			return default;
		// Fall back on softening the separate sin and cos calls if available.
		let sinLC = RTLIB.GetFP("SIN", type);
		let cosLC = RTLIB.GetFP("COS", type);
		SDValue softSin = default;
		SDValue softCos = default;
		if ((!mTLI.HasLibcall(sinLC)) || (!mTLI.HasLibcall(cosLC)))
		{
			CodeGenError.Fatal("do not know how to soften fsincos");
			let nvt = mTLI.GetTypeToTransformTo(type);
			softSin = softCos = mDAG.GetPoison(nvt);
		}
		else
		{
			softSin = SoftenFloatResUnary(n, sinLC);
			softCos = SoftenFloatResUnary(n, cosLC);
		}
		SetSoftenedFloat(SDValue(n, 0), softSin);
		SetSoftenedFloat(SDValue(n, 1), softCos);
		return default;
	}

	SDValue SoftenFloatResFMODF(SDNode n)
	{
		let type = n.GetType(0);
		if (SoftenFloatResUnaryWithTwoFPResults(n, RTLIB.GetFP("MODF", type), 0))
			return default;
		let nvt = mTLI.GetTypeToTransformTo(type);
		CodeGenError.Fatal("do not know how to soften fmodf");
		let poison = mDAG.GetPoison(nvt);
		SetSoftenedFloat(SDValue(n, 0), poison);
		SetSoftenedFloat(SDValue(n, 1), poison);
		return default;
	}

	SDValue SoftenFloatResFREM(SDNode n) => SoftenFloatResBinary(n, GetFPLibCall(n.GetType(0), RTLIB.REM_F32, RTLIB.REM_F64, RTLIB.REM_F80, RTLIB.REM_F128,
		RTLIB.REM_PPCF128));

	SDValue SoftenFloatResFRINT(SDNode n) => SoftenFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.RINT_F32, RTLIB.RINT_F64, RTLIB.RINT_F80, RTLIB.RINT_F128,
		RTLIB.RINT_PPCF128));

	SDValue SoftenFloatResFROUND(SDNode n) => SoftenFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.ROUND_F32, RTLIB.ROUND_F64, RTLIB.ROUND_F80,
		RTLIB.ROUND_F128, RTLIB.ROUND_PPCF128));

	SDValue SoftenFloatResFROUNDEVEN(SDNode n) => SoftenFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.ROUNDEVEN_F32, RTLIB.ROUNDEVEN_F64,
		RTLIB.ROUNDEVEN_F80, RTLIB.ROUNDEVEN_F128, RTLIB.ROUNDEVEN_PPCF128));

	SDValue SoftenFloatResFSIN(SDNode n) => SoftenFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.SIN_F32, RTLIB.SIN_F64, RTLIB.SIN_F80, RTLIB.SIN_F128,
		RTLIB.SIN_PPCF128));

	SDValue SoftenFloatResFSINH(SDNode n) => SoftenFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.SINH_F32, RTLIB.SINH_F64, RTLIB.SINH_F80, RTLIB.SINH_F128,
		RTLIB.SINH_PPCF128));

	SDValue SoftenFloatResFSQRT(SDNode n) => SoftenFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.SQRT_F32, RTLIB.SQRT_F64, RTLIB.SQRT_F80, RTLIB.SQRT_F128,
		RTLIB.SQRT_PPCF128));

	SDValue SoftenFloatResFSUB(SDNode n) => SoftenFloatResBinary(n, GetFPLibCall(n.GetType(0), RTLIB.SUB_F32, RTLIB.SUB_F64, RTLIB.SUB_F80, RTLIB.SUB_F128,
		RTLIB.SUB_PPCF128));

	SDValue SoftenFloatResFTAN(SDNode n) => SoftenFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.TAN_F32, RTLIB.TAN_F64, RTLIB.TAN_F80, RTLIB.TAN_F128,
		RTLIB.TAN_PPCF128));

	SDValue SoftenFloatResFTANH(SDNode n) => SoftenFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.TANH_F32, RTLIB.TANH_F64, RTLIB.TANH_F80, RTLIB.TANH_F128,
		RTLIB.TANH_PPCF128));

	SDValue SoftenFloatResFTRUNC(SDNode n) => SoftenFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.TRUNC_F32, RTLIB.TRUNC_F64, RTLIB.TRUNC_F80,
		RTLIB.TRUNC_F128, RTLIB.TRUNC_PPCF128));

	SDValue SoftenFloatResLOAD(SDNode n)
	{
		let l = (LoadSDNode)n;
		let type = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(type);
		SDLoc loc = n;
		let mmoFlags = l.mMMO.mFlags & ~(MachineMemOperand.Flags.Invariant | MachineMemOperand.Flags.Dereferenceable);
		SDValue newL = default;
		if (l.ExtensionType == LoadExtType.NonExtLoad)
		{
			newL = mDAG.GetLoad(l.AddressingMode, l.ExtensionType, nvt, loc, l.Chain, l.BasePtr, l.Offset, l.PointerInfo, nvt, l.BaseAlign, mmoFlags, l.AAInfo);
			// Legalized the chain result - switch anything that used the old chain to
			// use the new one.
			ReplaceValueWith(SDValue(n, 1), newL.GetValue(1));
			return newL;
		}
		// Do a non-extending load followed by FP_EXTEND.
		newL = mDAG.GetLoad(l.AddressingMode, LoadExtType.NonExtLoad, l.mMemoryVT, loc, l.Chain, l.BasePtr, l.Offset, l.PointerInfo, l.mMemoryVT, l.BaseAlign,
			mmoFlags, l.AAInfo);
		// Legalized the chain result - switch anything that used the old chain to
		// use the new one.
		ReplaceValueWith(SDValue(n, 1), newL.GetValue(1));
		let extendNode = mDAG.GetNode(ISD.FP_EXTEND, loc, type, newL);
		return BitConvertToInteger(extendNode);
	}

	SDValue SoftenFloatResATOMICLOAD(SDNode n)
	{
		let l = (AtomicSDNode)n;
		let type = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(type);
		SDLoc loc = n;
		if (l.ExtensionType == LoadExtType.NonExtLoad)
		{
			let newL = mDAG.GetAtomic(ISD.ATOMIC_LOAD, loc, nvt, mDAG.GetVTList(nvt, MVT.Other), SDValue[?](l.Chain, l.BasePtr), l.mMMO);
			// Legalized the chain result - switch anything that used the old chain to
			// use the new one.
			ReplaceValueWith(SDValue(n, 1), newL.GetValue(1));
			return newL;
		}
		Runtime.FatalError("softening fp extending atomic load not handled");
	}

	SDValue SoftenFloatResSELECT(SDNode n)
	{
		let lhs = GetSoftenedFloat(n[1]);
		let rhs = GetSoftenedFloat(n[2]);
		return mDAG.GetSelect(n, lhs.Type, n[0], lhs, rhs);
	}

	SDValue SoftenFloatResSELECTCC(SDNode n)
	{
		let lhs = GetSoftenedFloat(n[2]);
		let rhs = GetSoftenedFloat(n[3]);
		return mDAG.GetNode(ISD.SELECT_CC, n, lhs.Type, n[0], n[1], lhs, rhs, n[4]);
	}

	SDValue SoftenFloatResUNDEF(SDNode n) => mDAG.GetUndef(mTLI.GetTypeToTransformTo(n.GetType(0)));

	SDValue SoftenFloatResVAARG(SDNode n)
	{
		let chain = n[0];
		// Get the chain.
		let ptr = n[1];
		// Get the pointer.
		let type = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(type);
		SDLoc loc = n;
		SDValue newVAARG = default;
		newVAARG = mDAG.GetVAArg(nvt, loc, chain, ptr, n[2], (int)n.GetConstantOperand(3));
		// Legalized the chain result - switch anything that used the old chain to
		// use the new one.
		if (n != newVAARG.GetValue(1).mNode)
			ReplaceValueWith(SDValue(n, 1), newVAARG.GetValue(1));
		return newVAARG;
	}

	SDValue SoftenFloatResXINTTOFP(SDNode n)
	{
		let isStrict = n.IsStrictFPOpcode;
		let signed = (n.mOpcode == ISD.SINT_TO_FP) || (n.mOpcode == ISD.STRICT_SINT_TO_FP);
		let svt = (n[isStrict ? 1 : 0]).Type;
		let rvt = n.GetType(0);
		EVT nvt = default;
		SDLoc loc = n;
		// If the input is not legal, eg: i1 -> fp, then it needs to be promoted to
		// a larger type, eg: i8 -> fp.  Even if it is legal, no libcall may exactly
		// match.  Look for an appropriate libcall.
		var lc = RTLIB.UNKNOWN_LIBCALL;
		for (int t = (int)MVT.cFirstInteger; (t <= (int)MVT.cLastInteger) && (lc == RTLIB.UNKNOWN_LIBCALL); t++)
		{
			nvt = (MVT)t;
			// The source needs to big enough to hold the operand.
			if (nvt.BitsGE(svt))
				lc = signed ? RTLIB.GetSIntToFP(nvt, rvt) : RTLIB.GetUIntToFP(nvt, rvt);
		}
		let chain = isStrict ? n[0] : SDValue();
		// Sign/zero extend the argument if the libcall takes a larger type.
		let op = mDAG.GetNode(signed ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND, loc, nvt, n[isStrict ? 1 : 0]);
		MakeLibCallOptions callOptions = default;
		callOptions.mIsSigned = signed;
		EVT[?] softTypes = .(svt);
		callOptions.SetTypesBeforeSoften(softTypes, rvt);
		let tmp = mTLI.MakeLibCall(mDAG, lc, mTLI.GetTypeToTransformTo(rvt), op, callOptions, loc, chain);
		if (isStrict)
			ReplaceValueWith(SDValue(n, 1), tmp.chain);
		return tmp.result;
	}

	SDValue SoftenFloatResVECREDUCE(SDNode n)
	{
		// Expand and soften recursively.
		ReplaceValueWith(SDValue(n, 0), mTLI.ExpandVecReduce(n, mDAG));
		return default;
	}

	SDValue SoftenFloatResVECREDUCESEQ(SDNode n)
	{
		ReplaceValueWith(SDValue(n, 0), mTLI.ExpandVecReduceSeq(n, mDAG));
		return default;
	}

	///  Convert Float Operand to Integer
	bool SoftenFloatOperand(SDNode n, int opNo)
	{
		SDValue res = default;
		switch (n.mOpcode)
		{
		case ISD.BITCAST:
			res = SoftenFloatOpBITCAST(n);
		case ISD.BR_CC:
			res = SoftenFloatOpBRCC(n);
		case ISD.STRICT_FP_TO_FP16, ISD.FP_TO_FP16, ISD.FP_TO_BF16, ISD.STRICT_FP_TO_BF16, ISD.STRICT_FP_ROUND, ISD.FP_ROUND:
			res = SoftenFloatOpFPROUND(n);
		case ISD.STRICT_FP_TO_SINT, ISD.STRICT_FP_TO_UINT, ISD.FP_TO_SINT, ISD.FP_TO_UINT:
			res = SoftenFloatOpFPTOXINT(n);
		case ISD.FP_TO_SINT_SAT, ISD.FP_TO_UINT_SAT:
			res = SoftenFloatOpFPTOXINTSAT(n);
		case ISD.STRICT_LROUND, ISD.LROUND:
			res = SoftenFloatOpLROUND(n);
		case ISD.STRICT_LLROUND, ISD.LLROUND:
			res = SoftenFloatOpLLROUND(n);
		case ISD.STRICT_LRINT, ISD.LRINT:
			res = SoftenFloatOpLRINT(n);
		case ISD.STRICT_LLRINT, ISD.LLRINT:
			res = SoftenFloatOpLLRINT(n);
		case ISD.SELECT_CC:
			res = SoftenFloatOpSELECTCC(n);
		case ISD.STRICT_FSETCC, ISD.STRICT_FSETCCS, ISD.SETCC:
			res = SoftenFloatOpSETCC(n);
		case ISD.STORE:
			res = SoftenFloatOpSTORE(n, opNo);
		case ISD.ATOMIC_STORE:
			res = SoftenFloatOpATOMICSTORE(n, opNo);
		case ISD.FCOPYSIGN:
			res = SoftenFloatOpFCOPYSIGN(n);
		case ISD.FAKE_USE:
			res = SoftenFloatOpFAKEUSE(n);
		case ISD.STACKMAP:
			res = SoftenFloatOpSTACKMAP(n, opNo);
		case ISD.PATCHPOINT:
			res = SoftenFloatOpPATCHPOINT(n, opNo);
		default:
			CodeGenError.Fatal("Do not know how to soften this operator's operand!");
		}
		// If the result is null, the sub-method took care of registering results etc.
		if (res.mNode == null)
			return false;
		// If the result is N, the sub-method updated N in place.  Tell the legalizer
		// core about this to re-analyze.
		if (res.mNode == n)
			return true;
		ReplaceValueWith(SDValue(n, 0), res);
		return false;
	}

	SDValue SoftenFloatOpBITCAST(SDNode n)
	{
		let op0 = GetSoftenedFloat(n[0]);
		return mDAG.GetNode(ISD.BITCAST, n, n.GetType(0), op0);
	}

	SDValue SoftenFloatOpFPROUND(SDNode n)
	{
		// We actually deal with the partially-softened FP_TO_FP16 node too, which
		// returns an i16 so doesn't meet the constraints necessary for FP_ROUND.
		let isStrict = n.IsStrictFPOpcode;
		var op = n[isStrict ? 1 : 0];
		let svt = op.Type;
		let rvt = n.GetType(0);
		var floatRVT = rvt;
		if ((n.mOpcode == ISD.FP_TO_FP16) || (n.mOpcode == ISD.STRICT_FP_TO_FP16))
			floatRVT = MVT.f16;
		else if ((n.mOpcode == ISD.FP_TO_BF16) || (n.mOpcode == ISD.STRICT_FP_TO_BF16))
			floatRVT = MVT.bf16;
		let lc = RTLIB.GetFPRound(svt, floatRVT);
		let chain = isStrict ? n[0] : SDValue();
		op = GetSoftenedFloat(op);
		MakeLibCallOptions callOptions = default;
		EVT[?] softTypes = .(svt);
		callOptions.SetTypesBeforeSoften(softTypes, rvt);
		let tmp = mTLI.MakeLibCall(mDAG, lc, rvt, op, callOptions, n, chain);
		if (isStrict)
		{
			ReplaceValueWith(SDValue(n, 1), tmp.chain);
			ReplaceValueWith(SDValue(n, 0), tmp.result);
			return default;
		}
		return tmp.result;
	}

	SDValue SoftenFloatOpBRCC(SDNode n)
	{
		var newLHS = n[2];
		var newRHS = n[3];
		var ccCode = ((CondCodeSDNode)n[1].mNode).mCondition;
		let type = newLHS.Type;
		newLHS = GetSoftenedFloat(newLHS);
		newRHS = GetSoftenedFloat(newRHS);
		mTLI.SoftenSetCCOperands(mDAG, type, ref newLHS, ref newRHS, ref ccCode, n, n[2], n[3]);
		// If softenSetCCOperands returned a scalar, we need to compare the result
		// against zero to select between true and false values.
		if (newRHS.mNode == null)
		{
			newRHS = mDAG.GetConstant(0, n, newLHS.Type);
			ccCode = CondCode.SETNE;
		}
		// Update N to have the operands specified.
		return SDValue(mDAG.UpdateNodeOperands(n, n[0], mDAG.GetCondCode(ccCode), newLHS, newRHS, n[4]), 0);
	}

	/// Even if the result type is legal, no libcall may exactly match. (e.g. We
	/// don't have FP-i8 conversions) This helper method looks for an appropriate
	/// promoted libcall.
	static RTLIB FindFPToIntLibcall(EVT srcVT, EVT retVT, ref EVT promoted, bool signed)
	{
		var lc = RTLIB.UNKNOWN_LIBCALL;
		for (int intVT = (int)MVT.cFirstInteger; (intVT <= (int)MVT.cLastInteger) && (lc == RTLIB.UNKNOWN_LIBCALL); intVT++)
		{
			promoted = (MVT)intVT;
			// The type needs to big enough to hold the result.
			if (promoted.BitsGE(retVT))
				lc = signed ? RTLIB.GetFPToSInt(srcVT, promoted) : RTLIB.GetFPToUInt(srcVT, promoted);
		}
		return lc;
	}

	SDValue SoftenFloatOpFPTOXINT(SDNode n)
	{
		let isStrict = n.IsStrictFPOpcode;
		let signed = (n.mOpcode == ISD.FP_TO_SINT) || (n.mOpcode == ISD.STRICT_FP_TO_SINT);
		var op = n[isStrict ? 1 : 0];
		let svt = op.Type;
		let rvt = n.GetType(0);
		EVT nvt = default;
		SDLoc loc = n;
		// If the result is not legal, eg: fp -> i1, then it needs to be promoted to
		// a larger type, eg: fp -> i32. Even if it is legal, no libcall may exactly
		// match, eg. we don't have fp -> i8 conversions.
		// Look for an appropriate libcall.
		let lc = FindFPToIntLibcall(svt, rvt, ref nvt, signed);
		op = GetSoftenedFloat(op);
		let chain = isStrict ? n[0] : SDValue();
		MakeLibCallOptions callOptions = default;
		EVT[?] softTypes = .(svt);
		callOptions.SetTypesBeforeSoften(softTypes, rvt);
		let tmp = mTLI.MakeLibCall(mDAG, lc, nvt, op, callOptions, loc, chain);
		// Truncate the result if the libcall returns a larger type.
		let res = mDAG.GetNode(ISD.TRUNCATE, loc, rvt, tmp.result);
		if (!isStrict)
			return res;
		ReplaceValueWith(SDValue(n, 1), tmp.chain);
		ReplaceValueWith(SDValue(n, 0), res);
		return default;
	}

	SDValue SoftenFloatOpFPTOXINTSAT(SDNode n)
	{
		let res = mTLI.ExpandFPTOINTSAT(n, mDAG);
		return res;
	}

	SDValue SoftenFloatOpSELECTCC(SDNode n)
	{
		var newLHS = n[0];
		var newRHS = n[1];
		var ccCode = ((CondCodeSDNode)n[4].mNode).mCondition;
		let type = newLHS.Type;
		newLHS = GetSoftenedFloat(newLHS);
		newRHS = GetSoftenedFloat(newRHS);
		mTLI.SoftenSetCCOperands(mDAG, type, ref newLHS, ref newRHS, ref ccCode, n, n[0], n[1]);
		// If softenSetCCOperands returned a scalar, we need to compare the result
		// against zero to select between true and false values.
		if (newRHS.mNode == null)
		{
			newRHS = mDAG.GetConstant(0, n, newLHS.Type);
			ccCode = CondCode.SETNE;
		}
		// Update N to have the operands specified.
		return SDValue(mDAG.UpdateNodeOperands(n, newLHS, newRHS, n[2], n[3], mDAG.GetCondCode(ccCode)), 0);
	}

	SDValue SoftenFloatOpSETCC(SDNode n)
	{
		let isStrict = n.IsStrictFPOpcode;
		let op0 = n[isStrict ? 1 : 0];
		let op1 = n[isStrict ? 2 : 1];
		var chain = isStrict ? n[0] : SDValue();
		var ccCode = ((CondCodeSDNode)(n[isStrict ? 3 : 2]).mNode).mCondition;
		let type = op0.Type;
		var newLHS = GetSoftenedFloat(op0);
		var newRHS = GetSoftenedFloat(op1);
		mTLI.SoftenSetCCOperands(mDAG, type, ref newLHS, ref newRHS, ref ccCode, n, op0, op1, ref chain, n.mOpcode == ISD.STRICT_FSETCCS);
		// Update N to have the operands specified.
		if (newRHS.mNode != null)
		{
			if (isStrict)
				newLHS = mDAG.GetNode(ISD.SETCC, n, n.GetType(0), newLHS, newRHS, mDAG.GetCondCode(ccCode));
			else
				return SDValue(mDAG.UpdateNodeOperands(n, newLHS, newRHS, mDAG.GetCondCode(ccCode)), 0);
		}
		// Otherwise, softenSetCCOperands returned a scalar, use it.
		if (isStrict)
		{
			ReplaceValueWith(SDValue(n, 0), newLHS);
			ReplaceValueWith(SDValue(n, 1), chain);
			return default;
		}
		return newLHS;
	}

	SDValue SoftenFloatOpSTORE(SDNode n, int opNo)
	{
		let st = (StoreSDNode)n;
		var val = st.Val;
		SDLoc loc = n;
		if (st.IsTruncatingStore)
			val = BitConvertToInteger(mDAG.GetNode(ISD.FP_ROUND, loc, st.mMemoryVT, val, mDAG.GetIntPtrConstant(0, loc, true)));
		else
			val = GetSoftenedFloat(val);
		return mDAG.GetStore(st.Chain, loc, val, st.BasePtr, st.mMMO);
	}

	SDValue SoftenFloatOpATOMICSTORE(SDNode n, int opNo)
	{
		let st = (AtomicSDNode)n;
		let val = st.Val;
		let type = val.Type;
		SDLoc loc = n;
		let newVal = GetSoftenedFloat(val);
		return mDAG.GetAtomic(ISD.ATOMIC_STORE, loc, type, st.Chain, newVal, st.BasePtr, st.mMMO);
	}

	SDValue SoftenFloatOpFCOPYSIGN(SDNode n)
	{
		let lhs = n[0];
		var rhs = BitConvertToInteger(n[1]);
		SDLoc loc = n;
		let lvt = lhs.Type;
		let ilvt = EVT.Integer(lvt.Bits);
		let rvt = rhs.Type;
		int lSize = lvt.Bits;
		int rSize = rvt.Bits;
		// Shift right or sign-extend it if the two operands have different types.
		int sizeDiff = rSize - lSize;
		if (sizeDiff > 0)
		{
			rhs = mDAG.GetNode(ISD.SRL, loc, rvt, rhs, mDAG.GetConstant((uint64)sizeDiff, loc, mTLI.GetShiftAmountTy(rhs.Type, mDAG.mDataLayout)));
			rhs = mDAG.GetNode(ISD.TRUNCATE, loc, ilvt, rhs);
		}
		else if (sizeDiff < 0)
		{
			rhs = mDAG.GetNode(ISD.ANY_EXTEND, loc, lvt, rhs);
			rhs = mDAG.GetNode(ISD.SHL, loc, ilvt, rhs, mDAG.GetConstant((uint64)-sizeDiff, loc, mTLI.GetShiftAmountTy(rhs.Type, mDAG.mDataLayout)));
		}
		rhs = mDAG.GetBitcast(lvt, rhs);
		return mDAG.GetNode(ISD.FCOPYSIGN, loc, lvt, lhs, rhs);
	}

	SDValue SoftenFloatOpUnary(SDNode n, RTLIB lc)
	{
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		let isStrict = n.IsStrictFPOpcode;
		int offset = isStrict ? 1 : 0;
		let op = GetSoftenedFloat(n[0 + offset]);
		let chain = isStrict ? n[0] : SDValue();
		MakeLibCallOptions callOptions = default;
		let opVT = n[0 + offset].Type;
		EVT[?] softTypes = .(opVT);
		callOptions.SetTypesBeforeSoften(softTypes, n.GetType(0));
		let tmp = mTLI.MakeLibCall(mDAG, lc, nvt, op, callOptions, n, chain);
		if (isStrict)
		{
			ReplaceValueWith(SDValue(n, 1), tmp.chain);
			ReplaceValueWith(SDValue(n, 0), tmp.result);
			return default;
		}
		return tmp.result;
	}

	SDValue SoftenFloatOpLROUND(SDNode n)
	{
		let opVT = (n[n.IsStrictFPOpcode ? 1 : 0]).Type;
		return SoftenFloatOpUnary(n, GetFPLibCall(opVT, RTLIB.LROUND_F32, RTLIB.LROUND_F64, RTLIB.LROUND_F80, RTLIB.LROUND_F128, RTLIB.LROUND_PPCF128));
	}

	SDValue SoftenFloatOpLLROUND(SDNode n)
	{
		let opVT = (n[n.IsStrictFPOpcode ? 1 : 0]).Type;
		return SoftenFloatOpUnary(n, GetFPLibCall(opVT, RTLIB.LLROUND_F32, RTLIB.LLROUND_F64, RTLIB.LLROUND_F80, RTLIB.LLROUND_F128, RTLIB.LLROUND_PPCF128));
	}

	SDValue SoftenFloatOpLRINT(SDNode n)
	{
		let opVT = (n[n.IsStrictFPOpcode ? 1 : 0]).Type;
		return SoftenFloatOpUnary(n, GetFPLibCall(opVT, RTLIB.LRINT_F32, RTLIB.LRINT_F64, RTLIB.LRINT_F80, RTLIB.LRINT_F128, RTLIB.LRINT_PPCF128));
	}

	SDValue SoftenFloatOpLLRINT(SDNode n)
	{
		let opVT = (n[n.IsStrictFPOpcode ? 1 : 0]).Type;
		return SoftenFloatOpUnary(n, GetFPLibCall(opVT, RTLIB.LLRINT_F32, RTLIB.LLRINT_F64, RTLIB.LLRINT_F80, RTLIB.LLRINT_F128, RTLIB.LLRINT_PPCF128));
	}

	SDValue SoftenFloatOpFAKEUSE(SDNode n)
	{
		let op1 = BitConvertToInteger(n[1]);
		return mDAG.GetNode(n.mOpcode, n, n.GetType(0), n[0], op1);
	}

	SDValue SoftenFloatOpSTACKMAP(SDNode n, int opNo)
	{
		// Because the first two arguments are guaranteed legal.
		let newOps = scope List<SDValue>(n.Operands);
		newOps[opNo] = GetSoftenedFloat(newOps[opNo]);
		return SDValue(mDAG.UpdateNodeOperands(n, newOps), 0);
	}

	SDValue SoftenFloatOpPATCHPOINT(SDNode n, int opNo)
	{
		let newOps = scope List<SDValue>(n.Operands);
		newOps[opNo] = GetSoftenedFloat(newOps[opNo]);
		return SDValue(mDAG.UpdateNodeOperands(n, newOps), 0);
	}

	///  Float Result Expansion
	/// ExpandFloatResult - This method is called when the specified result of the
	/// specified node is found to need expansion.  At this point, the node may also
	/// have invalid operands or may have other results that need promotion, we just
	/// know that (at least) one result needs expansion.
	void ExpandFloatResult(SDNode n, int resNo)
	{
		SDValue lo = default;
		SDValue hi = default;
		lo = hi = default;
		// See if the target wants to custom expand this node.
		if (CustomLowerNode(n, n.GetType(resNo), true))
			return;
		switch (n.mOpcode)
		{
		// clang-format off
		case ISD.POISON, ISD.UNDEF:
			SplitResUNDEF(n, ref lo, ref hi);
		case ISD.SELECT:
			SplitResSelect(n, ref lo, ref hi);
		case ISD.SELECT_CC:
			SplitResSELECTCC(n, ref lo, ref hi);
		case ISD.MERGE_VALUES:
			ExpandResMERGEVALUES(n, resNo, ref lo, ref hi);
		case ISD.BITCAST:
			ExpandResBITCAST(n, ref lo, ref hi);
		case ISD.BUILD_PAIR:
			ExpandResBUILDPAIR(n, ref lo, ref hi);
		case ISD.EXTRACT_ELEMENT:
			ExpandResEXTRACTELEMENT(n, ref lo, ref hi);
		case ISD.EXTRACT_VECTOR_ELT:
			ExpandResEXTRACTVECTORELT(n, ref lo, ref hi);
		case ISD.VAARG:
			ExpandResVAARG(n, ref lo, ref hi);
		case ISD.ConstantFP:
			ExpandFloatResConstantFP(n, ref lo, ref hi);
		case ISD.AssertNoFPClass:
			ExpandFloatResAssertNoFPClass(n, ref lo, ref hi);
		case ISD.FABS:
			ExpandFloatResFABS(n, ref lo, ref hi);
		case ISD.STRICT_FMINNUM, ISD.FMINNUM:
			ExpandFloatResFMINNUM(n, ref lo, ref hi);
		case ISD.STRICT_FMAXNUM, ISD.FMAXNUM:
			ExpandFloatResFMAXNUM(n, ref lo, ref hi);
		case ISD.FMINIMUMNUM:
			ExpandFloatResFMINIMUMNUM(n, ref lo, ref hi);
		case ISD.FMAXIMUMNUM:
			ExpandFloatResFMAXIMUMNUM(n, ref lo, ref hi);
		case ISD.STRICT_FADD, ISD.FADD:
			ExpandFloatResFADD(n, ref lo, ref hi);
		case ISD.STRICT_FACOS, ISD.FACOS:
			ExpandFloatResFACOS(n, ref lo, ref hi);
		case ISD.STRICT_FASIN, ISD.FASIN:
			ExpandFloatResFASIN(n, ref lo, ref hi);
		case ISD.STRICT_FATAN, ISD.FATAN:
			ExpandFloatResFATAN(n, ref lo, ref hi);
		case ISD.STRICT_FATAN2, ISD.FATAN2:
			ExpandFloatResFATAN2(n, ref lo, ref hi);
		case ISD.FCBRT:
			ExpandFloatResFCBRT(n, ref lo, ref hi);
		case ISD.STRICT_FCEIL, ISD.FCEIL:
			ExpandFloatResFCEIL(n, ref lo, ref hi);
		case ISD.FCOPYSIGN:
			ExpandFloatResFCOPYSIGN(n, ref lo, ref hi);
		case ISD.STRICT_FCOS, ISD.FCOS:
			ExpandFloatResFCOS(n, ref lo, ref hi);
		case ISD.STRICT_FCOSH, ISD.FCOSH:
			ExpandFloatResFCOSH(n, ref lo, ref hi);
		case ISD.STRICT_FDIV, ISD.FDIV:
			ExpandFloatResFDIV(n, ref lo, ref hi);
		case ISD.STRICT_FEXP, ISD.FEXP:
			ExpandFloatResFEXP(n, ref lo, ref hi);
		case ISD.STRICT_FEXP2, ISD.FEXP2:
			ExpandFloatResFEXP2(n, ref lo, ref hi);
		case ISD.FEXP10:
			ExpandFloatResFEXP10(n, ref lo, ref hi);
		case ISD.STRICT_FFLOOR, ISD.FFLOOR:
			ExpandFloatResFFLOOR(n, ref lo, ref hi);
		case ISD.STRICT_FLOG, ISD.FLOG:
			ExpandFloatResFLOG(n, ref lo, ref hi);
		case ISD.STRICT_FLOG2, ISD.FLOG2:
			ExpandFloatResFLOG2(n, ref lo, ref hi);
		case ISD.STRICT_FLOG10, ISD.FLOG10:
			ExpandFloatResFLOG10(n, ref lo, ref hi);
		case ISD.STRICT_FMA, ISD.FMA:
			ExpandFloatResFMA(n, ref lo, ref hi);
		case ISD.STRICT_FMUL, ISD.FMUL:
			ExpandFloatResFMUL(n, ref lo, ref hi);
		case ISD.STRICT_FNEARBYINT, ISD.FNEARBYINT:
			ExpandFloatResFNEARBYINT(n, ref lo, ref hi);
		case ISD.FNEG:
			ExpandFloatResFNEG(n, ref lo, ref hi);
		case ISD.STRICT_FP_EXTEND, ISD.FP_EXTEND:
			ExpandFloatResFPEXTEND(n, ref lo, ref hi);
		case ISD.STRICT_FPOW, ISD.FPOW:
			ExpandFloatResFPOW(n, ref lo, ref hi);
		case ISD.STRICT_FPOWI, ISD.FPOWI:
			ExpandFloatResFPOWI(n, ref lo, ref hi);
		case ISD.FLDEXP, ISD.STRICT_FLDEXP:
			ExpandFloatResFLDEXP(n, ref lo, ref hi);
		case ISD.FREEZE:
			ExpandFloatResFREEZE(n, ref lo, ref hi);
		case ISD.STRICT_FRINT, ISD.FRINT:
			ExpandFloatResFRINT(n, ref lo, ref hi);
		case ISD.STRICT_FROUND, ISD.FROUND:
			ExpandFloatResFROUND(n, ref lo, ref hi);
		case ISD.STRICT_FROUNDEVEN, ISD.FROUNDEVEN:
			ExpandFloatResFROUNDEVEN(n, ref lo, ref hi);
		case ISD.STRICT_FSIN, ISD.FSIN:
			ExpandFloatResFSIN(n, ref lo, ref hi);
		case ISD.STRICT_FSINH, ISD.FSINH:
			ExpandFloatResFSINH(n, ref lo, ref hi);
		case ISD.STRICT_FSQRT, ISD.FSQRT:
			ExpandFloatResFSQRT(n, ref lo, ref hi);
		case ISD.STRICT_FSUB, ISD.FSUB:
			ExpandFloatResFSUB(n, ref lo, ref hi);
		case ISD.STRICT_FTAN, ISD.FTAN:
			ExpandFloatResFTAN(n, ref lo, ref hi);
		case ISD.STRICT_FTANH, ISD.FTANH:
			ExpandFloatResFTANH(n, ref lo, ref hi);
		case ISD.STRICT_FTRUNC, ISD.FTRUNC:
			ExpandFloatResFTRUNC(n, ref lo, ref hi);
		case ISD.LOAD:
			ExpandFloatResLOAD(n, ref lo, ref hi);
		case ISD.STRICT_SINT_TO_FP, ISD.STRICT_UINT_TO_FP, ISD.SINT_TO_FP, ISD.UINT_TO_FP:
			ExpandFloatResXINTTOFP(n, ref lo, ref hi);
		case ISD.STRICT_FREM, ISD.FREM:
			ExpandFloatResFREM(n, ref lo, ref hi);
		case ISD.FMODF:
			ExpandFloatResFMODF(n);
		case ISD.FSINCOS:
			ExpandFloatResFSINCOS(n);
		case ISD.FSINCOSPI:
			ExpandFloatResFSINCOSPI(n);
		default:
			CodeGenError.Fatal("Do not know how to expand the result of this operator!");
		// clang-format on
		}
		// If Lo/Hi is null, the sub-method took care of registering results etc.
		if (lo.mNode != null)
			SetExpandedFloat(SDValue(n, resNo), lo, hi);
	}

	void ExpandFloatResConstantFP(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		let c = ((ConstantFPSDNode)n).APFValue.mBits;
		SDLoc loc = n;
		let sem = nvt.FloatKind;
		lo = mDAG.GetConstantFP(APFloat(sem, c.Extract(64, 64)), loc, nvt);
		hi = mDAG.GetConstantFP(APFloat(sem, c.Extract(64, 0)), loc, nvt);
	}

	void ExpandFloatResUnary(SDNode n, RTLIB lc, ref SDValue lo, ref SDValue hi)
	{
		let isStrict = n.IsStrictFPOpcode;
		int offset = isStrict ? 1 : 0;
		let op = n[0 + offset];
		let chain = isStrict ? n[0] : SDValue();
		MakeLibCallOptions callOptions = default;
		let tmp = mTLI.MakeLibCall(mDAG, lc, n.GetType(0), op, callOptions, n, chain);
		if (isStrict)
			ReplaceValueWith(SDValue(n, 1), tmp.chain);
		GetPairElements(tmp.result, ref lo, ref hi);
	}

	void ExpandFloatResBinary(SDNode n, RTLIB lc, ref SDValue lo, ref SDValue hi)
	{
		let isStrict = n.IsStrictFPOpcode;
		int offset = isStrict ? 1 : 0;
		SDValue[?] ops = .(n[0 + offset], n[1 + offset]);
		let chain = isStrict ? n[0] : SDValue();
		MakeLibCallOptions callOptions = default;
		let tmp = mTLI.MakeLibCall(mDAG, lc, n.GetType(0), ops, callOptions, n, chain);
		if (isStrict)
			ReplaceValueWith(SDValue(n, 1), tmp.chain);
		GetPairElements(tmp.result, ref lo, ref hi);
	}

	void ExpandFloatResFMODF(SDNode n)
	{
		ExpandFloatResUnaryWithTwoFPResults(n, RTLIB.GetFP("MODF", n.GetType(0)), 0);
	}

	void ExpandFloatResFSINCOS(SDNode n)
	{
		ExpandFloatResUnaryWithTwoFPResults(n, RTLIB.GetFP("SINCOS", n.GetType(0)));
	}

	void ExpandFloatResFSINCOSPI(SDNode n)
	{
		ExpandFloatResUnaryWithTwoFPResults(n, RTLIB.GetFP("SINCOSPI", n.GetType(0)));
	}

	void ExpandFloatResUnaryWithTwoFPResults(SDNode n, RTLIB lc, int? callRetResNo = default)
	{
		let results = scope List<SDValue>();
		mTLI.ExpandMultipleResultFPLibCall(mDAG, lc, n, results, callRetResNo);
		for (int resNo < results.Count)
		{
			let res = results[resNo];
			SDValue lo = default;
			SDValue hi = default;
			GetPairElements(res, ref lo, ref hi);
			SetExpandedFloat(SDValue(n, (int)resNo), lo, hi);
		}
	}

	void ExpandFloatResFABS(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		SDValue tmp = default;
		GetExpandedFloat(n[0], ref lo, ref tmp);
		hi = mDAG.GetNode(ISD.FABS, loc, tmp.Type, tmp);
		// Lo = Hi==fabs(Hi) ? Lo : -Lo;
		lo = mDAG.GetSelectCC(loc, tmp, hi, lo, mDAG.GetNode(ISD.FNEG, loc, lo.Type, lo), CondCode.SETEQ);
	}

	void ExpandFloatResFMINNUM(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResBinary(n, GetFPLibCall(n.GetType(0), RTLIB.FMIN_F32, RTLIB.FMIN_F64, RTLIB.FMIN_F80, RTLIB.FMIN_F128, RTLIB.FMIN_PPCF128), ref lo,
			ref hi);
	}

	void ExpandFloatResFMAXNUM(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResBinary(n, GetFPLibCall(n.GetType(0), RTLIB.FMAX_F32, RTLIB.FMAX_F64, RTLIB.FMAX_F80, RTLIB.FMAX_F128, RTLIB.FMAX_PPCF128), ref lo,
			ref hi);
	}

	void ExpandFloatResFMINIMUMNUM(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResBinary(n, GetFPLibCall(n.GetType(0), RTLIB.FMINIMUM_NUM_F32, RTLIB.FMINIMUM_NUM_F64, RTLIB.FMINIMUM_NUM_F80, RTLIB.FMINIMUM_NUM_F128,
			RTLIB.FMINIMUM_NUM_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFMAXIMUMNUM(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResBinary(n, GetFPLibCall(n.GetType(0), RTLIB.FMAXIMUM_NUM_F32, RTLIB.FMAXIMUM_NUM_F64, RTLIB.FMAXIMUM_NUM_F80, RTLIB.FMAXIMUM_NUM_F128,
			RTLIB.FMAXIMUM_NUM_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFADD(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResBinary(n, GetFPLibCall(n.GetType(0), RTLIB.ADD_F32, RTLIB.ADD_F64, RTLIB.ADD_F80, RTLIB.ADD_F128, RTLIB.ADD_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFACOS(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.ACOS_F32, RTLIB.ACOS_F64, RTLIB.ACOS_F80, RTLIB.ACOS_F128, RTLIB.ACOS_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFASIN(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.ASIN_F32, RTLIB.ASIN_F64, RTLIB.ASIN_F80, RTLIB.ASIN_F128, RTLIB.ASIN_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFATAN(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.ATAN_F32, RTLIB.ATAN_F64, RTLIB.ATAN_F80, RTLIB.ATAN_F128, RTLIB.ATAN_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFATAN2(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResBinary(n, GetFPLibCall(n.GetType(0), RTLIB.ATAN2_F32, RTLIB.ATAN2_F64, RTLIB.ATAN2_F80, RTLIB.ATAN2_F128, RTLIB.ATAN2_PPCF128), ref lo,
			ref hi);
	}

	void ExpandFloatResFCBRT(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.CBRT_F32, RTLIB.CBRT_F64, RTLIB.CBRT_F80, RTLIB.CBRT_F128, RTLIB.CBRT_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFCEIL(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.CEIL_F32, RTLIB.CEIL_F64, RTLIB.CEIL_F80, RTLIB.CEIL_F128, RTLIB.CEIL_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFCOPYSIGN(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResBinary(n, GetFPLibCall(n.GetType(0), RTLIB.COPYSIGN_F32, RTLIB.COPYSIGN_F64, RTLIB.COPYSIGN_F80, RTLIB.COPYSIGN_F128,
			RTLIB.COPYSIGN_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFCOS(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.COS_F32, RTLIB.COS_F64, RTLIB.COS_F80, RTLIB.COS_F128, RTLIB.COS_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFCOSH(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.COSH_F32, RTLIB.COSH_F64, RTLIB.COSH_F80, RTLIB.COSH_F128, RTLIB.COSH_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFDIV(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResBinary(n, GetFPLibCall(n.GetType(0), RTLIB.DIV_F32, RTLIB.DIV_F64, RTLIB.DIV_F80, RTLIB.DIV_F128, RTLIB.DIV_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFEXP(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.EXP_F32, RTLIB.EXP_F64, RTLIB.EXP_F80, RTLIB.EXP_F128, RTLIB.EXP_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFEXP2(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.EXP2_F32, RTLIB.EXP2_F64, RTLIB.EXP2_F80, RTLIB.EXP2_F128, RTLIB.EXP2_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFEXP10(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.EXP10_F32, RTLIB.EXP10_F64, RTLIB.EXP10_F80, RTLIB.EXP10_F128, RTLIB.EXP10_PPCF128), ref lo,
			ref hi);
	}

	void ExpandFloatResFFLOOR(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.FLOOR_F32, RTLIB.FLOOR_F64, RTLIB.FLOOR_F80, RTLIB.FLOOR_F128, RTLIB.FLOOR_PPCF128), ref lo,
			ref hi);
	}

	void ExpandFloatResFLOG(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.LOG_F32, RTLIB.LOG_F64, RTLIB.LOG_F80, RTLIB.LOG_F128, RTLIB.LOG_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFLOG2(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.LOG2_F32, RTLIB.LOG2_F64, RTLIB.LOG2_F80, RTLIB.LOG2_F128, RTLIB.LOG2_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFLOG10(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.LOG10_F32, RTLIB.LOG10_F64, RTLIB.LOG10_F80, RTLIB.LOG10_F128, RTLIB.LOG10_PPCF128), ref lo,
			ref hi);
	}

	void ExpandFloatResFMA(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let isStrict = n.IsStrictFPOpcode;
		int offset = isStrict ? 1 : 0;
		SDValue[?] ops = .(n[0 + offset], n[1 + offset], n[2 + offset]);
		let chain = isStrict ? n[0] : SDValue();
		MakeLibCallOptions callOptions = default;
		let tmp = mTLI.MakeLibCall(mDAG, GetFPLibCall(n.GetType(0), RTLIB.FMA_F32, RTLIB.FMA_F64, RTLIB.FMA_F80, RTLIB.FMA_F128, RTLIB.FMA_PPCF128),
			n.GetType(0), ops, callOptions, n, chain);
		if (isStrict)
			ReplaceValueWith(SDValue(n, 1), tmp.chain);
		GetPairElements(tmp.result, ref lo, ref hi);
	}

	void ExpandFloatResFMUL(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResBinary(n, GetFPLibCall(n.GetType(0), RTLIB.MUL_F32, RTLIB.MUL_F64, RTLIB.MUL_F80, RTLIB.MUL_F128, RTLIB.MUL_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFNEARBYINT(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.NEARBYINT_F32, RTLIB.NEARBYINT_F64, RTLIB.NEARBYINT_F80, RTLIB.NEARBYINT_F128,
			RTLIB.NEARBYINT_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFNEG(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		GetExpandedFloat(n[0], ref lo, ref hi);
		lo = mDAG.GetNode(ISD.FNEG, loc, lo.Type, lo);
		hi = mDAG.GetNode(ISD.FNEG, loc, hi.Type, hi);
	}

	void ExpandFloatResAssertNoFPClass(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		// TODO: Handle ppcf128 by preserving AssertNoFPClass for one of the halves.
		SDLoc loc = n;
		GetExpandedFloat(n[0], ref lo, ref hi);
	}

	void ExpandFloatResFPEXTEND(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		SDLoc loc = n;
		let isStrict = n.IsStrictFPOpcode;
		SDValue chain = default;
		if (isStrict)
		{
			// If the expanded type is the same as the input type, just bypass the node.
			if (nvt == n[1].Type)
			{
				hi = n[1];
				chain = n[0];
			}
			else
			{
				// Other we need to extend.
				hi = mDAG.GetNode(ISD.STRICT_FP_EXTEND, loc, mDAG.GetVTList(nvt, MVT.Other), SDValue[?](n[0], n[1]));
				chain = hi.GetValue(1);
			}
		}
		else
			hi = mDAG.GetNode(ISD.FP_EXTEND, loc, nvt, n[0]);
		lo = mDAG.GetConstantFP(APFloat.Zero(nvt.FloatKind), loc, nvt);
		if (isStrict)
			ReplaceValueWith(SDValue(n, 1), chain);
	}

	void ExpandFloatResFPOW(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResBinary(n, GetFPLibCall(n.GetType(0), RTLIB.POW_F32, RTLIB.POW_F64, RTLIB.POW_F80, RTLIB.POW_F128, RTLIB.POW_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFPOWI(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResBinary(n, RTLIB.GetFP("POWI", n.GetType(0)), ref lo, ref hi);
	}

	void ExpandFloatResFLDEXP(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResBinary(n, RTLIB.GetFP("LDEXP", n.GetType(0)), ref lo, ref hi);
	}

	void ExpandFloatResFREEZE(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		SDLoc loc = n;
		GetExpandedFloat(n[0], ref lo, ref hi);
		lo = mDAG.GetNode(ISD.FREEZE, loc, lo.Type, lo);
		hi = mDAG.GetNode(ISD.FREEZE, loc, hi.Type, hi);
	}

	void ExpandFloatResFREM(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResBinary(n, GetFPLibCall(n.GetType(0), RTLIB.REM_F32, RTLIB.REM_F64, RTLIB.REM_F80, RTLIB.REM_F128, RTLIB.REM_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFRINT(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.RINT_F32, RTLIB.RINT_F64, RTLIB.RINT_F80, RTLIB.RINT_F128, RTLIB.RINT_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFROUND(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.ROUND_F32, RTLIB.ROUND_F64, RTLIB.ROUND_F80, RTLIB.ROUND_F128, RTLIB.ROUND_PPCF128), ref lo,
			ref hi);
	}

	void ExpandFloatResFROUNDEVEN(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.ROUNDEVEN_F32, RTLIB.ROUNDEVEN_F64, RTLIB.ROUNDEVEN_F80, RTLIB.ROUNDEVEN_F128,
			RTLIB.ROUNDEVEN_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFSIN(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.SIN_F32, RTLIB.SIN_F64, RTLIB.SIN_F80, RTLIB.SIN_F128, RTLIB.SIN_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFSINH(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.SINH_F32, RTLIB.SINH_F64, RTLIB.SINH_F80, RTLIB.SINH_F128, RTLIB.SINH_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFSQRT(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.SQRT_F32, RTLIB.SQRT_F64, RTLIB.SQRT_F80, RTLIB.SQRT_F128, RTLIB.SQRT_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFSUB(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResBinary(n, GetFPLibCall(n.GetType(0), RTLIB.SUB_F32, RTLIB.SUB_F64, RTLIB.SUB_F80, RTLIB.SUB_F128, RTLIB.SUB_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFTAN(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.TAN_F32, RTLIB.TAN_F64, RTLIB.TAN_F80, RTLIB.TAN_F128, RTLIB.TAN_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFTANH(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.TANH_F32, RTLIB.TANH_F64, RTLIB.TANH_F80, RTLIB.TANH_F128, RTLIB.TANH_PPCF128), ref lo, ref hi);
	}

	void ExpandFloatResFTRUNC(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		ExpandFloatResUnary(n, GetFPLibCall(n.GetType(0), RTLIB.TRUNC_F32, RTLIB.TRUNC_F64, RTLIB.TRUNC_F80, RTLIB.TRUNC_F128, RTLIB.TRUNC_PPCF128), ref lo,
			ref hi);
	}

	void ExpandFloatResLOAD(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		if (SDPattern.IsNormalLoad(n))
		{
			ExpandResNormalLoad(n, ref lo, ref hi);
			return;
		}
		let ld = (LoadSDNode)n;
		var chain = ld.Chain;
		let ptr = ld.BasePtr;
		SDLoc loc = n;
		let nvt = mTLI.GetTypeToTransformTo(ld.GetType(0));
		hi = mDAG.GetExtLoad(ld.ExtensionType, loc, nvt, chain, ptr, ld.mMemoryVT, ld.mMMO);
		// Remember the chain.
		chain = hi.GetValue(1);
		// The low part is zero.
		lo = mDAG.GetConstantFP(APFloat.Zero(nvt.FloatKind), loc, nvt);
		// Modified the chain - switch anything that used the old chain to use the
		// new one.
		ReplaceValueWith(SDValue(ld, 1), chain);
	}

	void ExpandFloatResXINTTOFP(SDNode n, ref SDValue lo, ref SDValue hi)
	{
		let type = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(type);
		let strict = n.IsStrictFPOpcode;
		var src = n[strict ? 1 : 0];
		var srcVT = src.Type;
		let isSigned = (n.mOpcode == ISD.SINT_TO_FP) || (n.mOpcode == ISD.STRICT_SINT_TO_FP);
		SDLoc loc = n;
		var chain = strict ? n[0] : mDAG.EntryNode;
		// TODO: Any other flags to propagate?
		SDNodeFlags flags = default;
		flags = flags.With(.NoFPExcept, n.mFlags.Has(.NoFPExcept));
		// First do an SINT_TO_FP, whether the original was signed or unsigned.
		// When promoting partial word types to i32 we must honor the signedness,
		// though.
		if (srcVT.BitsLE(MVT.i32))
		{
			// The integer can be represented exactly in an f64.
			lo = mDAG.GetConstantFP(APFloat.Zero(nvt.FloatKind), loc, nvt);
			if (strict)
			{
				hi = mDAG.GetNode(n.mOpcode, loc, mDAG.GetVTList(nvt, MVT.Other), SDValue[?](chain, src), flags);
				chain = hi.GetValue(1);
			}
			else
				hi = mDAG.GetNode(n.mOpcode, loc, nvt, src);
		}
		else
		{
			var lc = RTLIB.UNKNOWN_LIBCALL;
			if (srcVT.BitsLE(MVT.i64))
			{
				src = mDAG.GetNode(isSigned ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND, loc, MVT.i64, src);
				lc = RTLIB.SINTTOFP_I64_PPCF128;
			}
			else if (srcVT.BitsLE(MVT.i128))
			{
				src = mDAG.GetNode(ISD.SIGN_EXTEND, loc, MVT.i128, src);
				lc = RTLIB.SINTTOFP_I128_PPCF128;
			}
			MakeLibCallOptions callOptions = default;
			callOptions.mIsSigned = true;
			let tmp = mTLI.MakeLibCall(mDAG, lc, type, src, callOptions, loc, chain);
			if (strict)
				chain = tmp.chain;
			GetPairElements(tmp.result, ref lo, ref hi);
		}
		// No need to complement for unsigned 32-bit integers
		if (isSigned || srcVT.BitsLE(MVT.i32))
		{
			if (strict)
				ReplaceValueWith(SDValue(n, 1), chain);
			return;
		}
		// Unsigned - fix up the SINT_TO_FP value just calculated.
		// FIXME: For unsigned i128 to ppc_fp128 conversion, we need to carefully
		// keep semantics correctness if the integer is not exactly representable
		// here. See ExpandLegalINT_TO_FP.
		hi = mDAG.GetNode(ISD.BUILD_PAIR, loc, type, lo, hi);
		srcVT = src.Type;
		// x>=0 ? (ppcf128)(iN)x : (ppcf128)(iN)x + 2^N; N=32,64,128.
		const uint64[?] twoE32 = .(0x41f0000000000000, 0);
		const uint64[?] twoE64 = .(0x43f0000000000000, 0);
		const uint64[?] twoE128 = .(0x47f0000000000000, 0);
		Span<uint64> parts = default;
		switch (srcVT.Simple)
		{
		case MVT.i32:
			parts = twoE32;
		case MVT.i64:
			parts = twoE64;
		case MVT.i128:
			parts = twoE128;
		default:
			Runtime.FatalError("Unsupported UINT_TO_FP!");
		}
		// TODO: Are there other fast-math-flags to propagate to this FADD?
		let newLo = mDAG.GetConstantFP(APFloat(.PPCDoubleDouble, APInt(128, parts)), loc, MVT.ppcf128);
		if (strict)
		{
			lo = mDAG.GetNode(ISD.STRICT_FADD, loc, mDAG.GetVTList(type, MVT.Other), SDValue[?](chain, hi, newLo), flags);
			chain = lo.GetValue(1);
			ReplaceValueWith(SDValue(n, 1), chain);
		}
		else
			lo = mDAG.GetNode(ISD.FADD, loc, type, hi, newLo);
		lo = mDAG.GetSelectCC(loc, src, mDAG.GetConstant(0, loc, srcVT), lo, hi, CondCode.SETLT);
		GetPairElements(lo, ref lo, ref hi);
	}

	///  Float Operand Expansion
	/// ExpandFloatOperand - This method is called when the specified operand of the
	/// specified node is found to need expansion.  At this point, all of the result
	/// types of the node are known to be legal, but other operands of the node may
	/// need promotion or expansion as well as the specified one.
	bool ExpandFloatOperand(SDNode n, int opNo)
	{
		SDValue res = default;
		// See if the target wants to custom expand this node.
		if (CustomLowerNode(n, n[opNo].Type, false))
			return false;
		switch (n.mOpcode)
		{
		case ISD.BITCAST:
			res = ExpandOpBITCAST(n);
		case ISD.BUILD_VECTOR:
			res = ExpandOpBUILDVECTOR(n);
		case ISD.EXTRACT_ELEMENT:
			res = ExpandOpEXTRACTELEMENT(n);
		case ISD.BR_CC:
			res = ExpandFloatOpBRCC(n);
		case ISD.FCOPYSIGN:
			res = ExpandFloatOpFCOPYSIGN(n);
		case ISD.STRICT_FP_ROUND, ISD.FP_ROUND:
			res = ExpandFloatOpFPROUND(n);
		case ISD.STRICT_FP_TO_SINT, ISD.STRICT_FP_TO_UINT, ISD.FP_TO_SINT, ISD.FP_TO_UINT:
			res = ExpandFloatOpFPTOXINT(n);
		case ISD.LROUND:
			res = ExpandFloatOpLROUND(n);
		case ISD.LLROUND:
			res = ExpandFloatOpLLROUND(n);
		case ISD.LRINT:
			res = ExpandFloatOpLRINT(n);
		case ISD.LLRINT:
			res = ExpandFloatOpLLRINT(n);
		case ISD.SELECT_CC:
			res = ExpandFloatOpSELECTCC(n);
		case ISD.STRICT_FSETCC, ISD.STRICT_FSETCCS, ISD.SETCC:
			res = ExpandFloatOpSETCC(n);
		case ISD.STORE:
			res = ExpandFloatOpSTORE((StoreSDNode)n, opNo);
		default:
			CodeGenError.Fatal("Do not know how to expand this operator's operand!");
		}
		// If the result is null, the sub-method took care of registering results etc.
		if (res.mNode == null)
			return false;
		// If the result is N, the sub-method updated N in place.  Tell the legalizer
		// core about this.
		if (res.mNode == n)
			return true;
		ReplaceValueWith(SDValue(n, 0), res);
		return false;
	}

	/// FloatExpandSetCCOperands - Expand the operands of a comparison.  This code
	/// is shared among BR_CC, SELECT_CC, and SETCC handlers.
	void FloatExpandSetCCOperands(ref SDValue newLHS, ref SDValue newRHS, ref CondCode ccCode, SDLoc loc, ref SDValue chain, bool isSignaling = false)
	{
		SDValue lhsLo = default;
		SDValue lhsHi = default;
		SDValue rhsLo = default;
		SDValue rhsHi = default;
		GetExpandedFloat(newLHS, ref lhsLo, ref lhsHi);
		GetExpandedFloat(newRHS, ref rhsLo, ref rhsHi);
		// FIXME:  This generated code sucks.  We want to generate
		//         FCMPU crN, hi1, hi2
		//         BNE crN, L:
		//         FCMPU crN, lo1, lo2
		// The following can be improved, but not that much.
		SDValue tmp1 = default;
		SDValue tmp2 = default;
		SDValue tmp3 = default;
		SDValue outputChain = default;
		tmp1 = mDAG.GetSetCC(loc, GetSetCCResultType(lhsHi.Type), lhsHi, rhsHi, CondCode.SETOEQ, chain, isSignaling);
		outputChain = (tmp1.mNode.NumValues > 1) ? tmp1.GetValue(1) : SDValue();
		tmp2 = mDAG.GetSetCC(loc, GetSetCCResultType(lhsLo.Type), lhsLo, rhsLo, ccCode, outputChain, isSignaling);
		outputChain = (tmp2.mNode.NumValues > 1) ? tmp2.GetValue(1) : SDValue();
		tmp3 = mDAG.GetNode(ISD.AND, loc, tmp1.Type, tmp1, tmp2);
		tmp1 = mDAG.GetSetCC(loc, GetSetCCResultType(lhsHi.Type), lhsHi, rhsHi, CondCode.SETUNE, outputChain, isSignaling);
		outputChain = (tmp1.mNode.NumValues > 1) ? tmp1.GetValue(1) : SDValue();
		tmp2 = mDAG.GetSetCC(loc, GetSetCCResultType(lhsHi.Type), lhsHi, rhsHi, ccCode, outputChain, isSignaling);
		outputChain = (tmp2.mNode.NumValues > 1) ? tmp2.GetValue(1) : SDValue();
		tmp1 = mDAG.GetNode(ISD.AND, loc, tmp1.Type, tmp1, tmp2);
		newLHS = mDAG.GetNode(ISD.OR, loc, tmp1.Type, tmp1, tmp3);
		newRHS = default;
		// LHS is the result, not a compare.
		chain = outputChain;
	}

	SDValue ExpandFloatOpBRCC(SDNode n)
	{
		var newLHS = n[2];
		var newRHS = n[3];
		var ccCode = ((CondCodeSDNode)n[1].mNode).mCondition;
		SDValue chain = default;
		FloatExpandSetCCOperands(ref newLHS, ref newRHS, ref ccCode, n, ref chain);
		// If ExpandSetCCOperands returned a scalar, we need to compare the result
		// against zero to select between true and false values.
		if (newRHS.mNode == null)
		{
			newRHS = mDAG.GetConstant(0, n, newLHS.Type);
			ccCode = CondCode.SETNE;
		}
		// Update N to have the operands specified.
		return SDValue(mDAG.UpdateNodeOperands(n, n[0], mDAG.GetCondCode(ccCode), newLHS, newRHS, n[4]), 0);
	}

	SDValue ExpandFloatOpFCOPYSIGN(SDNode n)
	{
		SDValue lo = default;
		SDValue hi = default;
		GetExpandedFloat(n[1], ref lo, ref hi);
		// The ppcf128 value is providing only the sign; take it from the
		// higher-order double (which must have the larger magnitude).
		return mDAG.GetNode(ISD.FCOPYSIGN, n, n.GetType(0), n[0], hi);
	}

	SDValue ExpandFloatOpFPROUND(SDNode n)
	{
		let isStrict = n.IsStrictFPOpcode;
		SDValue lo = default;
		SDValue hi = default;
		GetExpandedFloat(n[isStrict ? 1 : 0], ref lo, ref hi);
		if (!isStrict)
			return mDAG.GetNode(ISD.FP_ROUND, n, n.GetType(0), hi, n[1]);
		// Eliminate the node if the input float type is the same as the output float
		// type.
		if (hi.Type == n.GetType(0))
		{
			// Connect the output chain to the input chain, unlinking the node.
			ReplaceValueWith(SDValue(n, 1), n[0]);
			ReplaceValueWith(SDValue(n, 0), hi);
			return default;
		}
		let expansion = mDAG.GetNode(ISD.STRICT_FP_ROUND, n, mDAG.GetVTList(n.GetType(0), MVT.Other), SDValue[?](n[0], hi, n[2]));
		ReplaceValueWith(SDValue(n, 1), expansion.GetValue(1));
		ReplaceValueWith(SDValue(n, 0), expansion);
		return default;
	}

	SDValue ExpandFloatOpFPTOXINT(SDNode n)
	{
		let rvt = n.GetType(0);
		SDLoc loc = n;
		let isStrict = n.IsStrictFPOpcode;
		let signed = (n.mOpcode == ISD.FP_TO_SINT) || (n.mOpcode == ISD.STRICT_FP_TO_SINT);
		let op = n[isStrict ? 1 : 0];
		let chain = isStrict ? n[0] : SDValue();
		EVT nvt = default;
		let lc = FindFPToIntLibcall(op.Type, rvt, ref nvt, signed);
		MakeLibCallOptions callOptions = default;
		let tmp = mTLI.MakeLibCall(mDAG, lc, nvt, op, callOptions, loc, chain);
		if (!isStrict)
			return tmp.result;
		ReplaceValueWith(SDValue(n, 1), tmp.chain);
		ReplaceValueWith(SDValue(n, 0), tmp.result);
		return default;
	}

	SDValue ExpandFloatOpSELECTCC(SDNode n)
	{
		var newLHS = n[0];
		var newRHS = n[1];
		var ccCode = ((CondCodeSDNode)n[4].mNode).mCondition;
		SDValue chain = default;
		FloatExpandSetCCOperands(ref newLHS, ref newRHS, ref ccCode, n, ref chain);
		// If ExpandSetCCOperands returned a scalar, we need to compare the result
		// against zero to select between true and false values.
		if (newRHS.mNode == null)
		{
			newRHS = mDAG.GetConstant(0, n, newLHS.Type);
			ccCode = CondCode.SETNE;
		}
		// Update N to have the operands specified.
		return SDValue(mDAG.UpdateNodeOperands(n, newLHS, newRHS, n[2], n[3], mDAG.GetCondCode(ccCode)), 0);
	}

	SDValue ExpandFloatOpSETCC(SDNode n)
	{
		let isStrict = n.IsStrictFPOpcode;
		var newLHS = n[isStrict ? 1 : 0];
		var newRHS = n[isStrict ? 2 : 1];
		var chain = isStrict ? n[0] : SDValue();
		var ccCode = ((CondCodeSDNode)(n[isStrict ? 3 : 2]).mNode).mCondition;
		FloatExpandSetCCOperands(ref newLHS, ref newRHS, ref ccCode, n, ref chain, n.mOpcode == ISD.STRICT_FSETCCS);
		// FloatExpandSetCCOperands always returned a scalar.
		if (chain.IsValid)
		{
			ReplaceValueWith(SDValue(n, 0), newLHS);
			ReplaceValueWith(SDValue(n, 1), chain);
			return default;
		}
		return newLHS;
	}

	SDValue ExpandFloatOpSTORE(SDNode n, int opNo)
	{
		if (SDPattern.IsNormalStore(n))
			return ExpandOpNormalStore(n, opNo);
		let st = (StoreSDNode)n;
		let chain = st.Chain;
		let ptr = st.BasePtr;
		let nvt = mTLI.GetTypeToTransformTo(st.Val.Type);
		SDValue lo = default;
		SDValue hi = default;
		GetExpandedOp(st.Val, ref lo, ref hi);
		return mDAG.GetTruncStore(chain, n, hi, ptr, st.mMemoryVT, st.mMMO);
	}

	SDValue ExpandFloatOpLROUND(SDNode n)
	{
		let rvt = n.GetType(0);
		let retVT = n[0].Type;
		MakeLibCallOptions callOptions = default;
		return mTLI.MakeLibCall(mDAG, GetFPLibCall(retVT, RTLIB.LROUND_F32, RTLIB.LROUND_F64, RTLIB.LROUND_F80, RTLIB.LROUND_F128, RTLIB.LROUND_PPCF128), rvt,
			n[0], callOptions, n).result;
	}

	SDValue ExpandFloatOpLLROUND(SDNode n)
	{
		let rvt = n.GetType(0);
		let retVT = n[0].Type;
		MakeLibCallOptions callOptions = default;
		return mTLI.MakeLibCall(mDAG, GetFPLibCall(retVT, RTLIB.LLROUND_F32, RTLIB.LLROUND_F64, RTLIB.LLROUND_F80, RTLIB.LLROUND_F128, RTLIB.LLROUND_PPCF128),
			rvt, n[0], callOptions, n).result;
	}

	SDValue ExpandFloatOpLRINT(SDNode n)
	{
		let rvt = n.GetType(0);
		let retVT = n[0].Type;
		MakeLibCallOptions callOptions = default;
		return mTLI.MakeLibCall(mDAG, GetFPLibCall(retVT, RTLIB.LRINT_F32, RTLIB.LRINT_F64, RTLIB.LRINT_F80, RTLIB.LRINT_F128, RTLIB.LRINT_PPCF128), rvt, n[0],
			callOptions, n).result;
	}

	SDValue ExpandFloatOpLLRINT(SDNode n)
	{
		let rvt = n.GetType(0);
		let retVT = n[0].Type;
		MakeLibCallOptions callOptions = default;
		return mTLI.MakeLibCall(mDAG, GetFPLibCall(retVT, RTLIB.LLRINT_F32, RTLIB.LLRINT_F64, RTLIB.LLRINT_F80, RTLIB.LLRINT_F128, RTLIB.LLRINT_PPCF128), rvt,
			n[0], callOptions, n).result;
	}

	///  Float Operand Promotion
	static int32 GetPromotionOpcode(EVT opVT, EVT retVT)
	{
		if (opVT == MVT.f16)
			return ISD.FP16_TO_FP;
		if (retVT == MVT.f16)
			return ISD.FP_TO_FP16;
		if (opVT == MVT.bf16)
			return ISD.BF16_TO_FP;
		if (retVT == MVT.bf16)
			return ISD.FP_TO_BF16;
		Runtime.FatalError("Attempt at an invalid promotion-related conversion");
	}

	static int32 GetPromotionOpcodeStrict(EVT opVT, EVT retVT)
	{
		if (opVT == MVT.f16)
			return ISD.STRICT_FP16_TO_FP;
		if (retVT == MVT.f16)
			return ISD.STRICT_FP_TO_FP16;
		if (opVT == MVT.bf16)
			return ISD.STRICT_BF16_TO_FP;
		if (retVT == MVT.bf16)
			return ISD.STRICT_FP_TO_BF16;
		Runtime.FatalError("Attempt at an invalid promotion-related conversion");
	}

	bool PromoteFloatOperand(SDNode n, int opNo)
	{
		SDValue r = default;
		if (CustomLowerNode(n, n[opNo].Type, false))
			return false;
		// Nodes that use a promotion-requiring floating point operand, but doesn't
		// produce a promotion-requiring floating point result, need to be legalized
		// to use the promoted float operand.  Nodes that produce at least one
		// promotion-requiring floating point result have their operands legalized as
		// a part of PromoteFloatResult.
		// clang-format off
		switch (n.mOpcode)
		{
		case ISD.BITCAST:
			r = PromoteFloatOpBITCAST(n, opNo);
		case ISD.FAKE_USE:
			r = PromoteFloatOpFAKEUSE(n, opNo);
		case ISD.FCOPYSIGN:
			r = PromoteFloatOpFCOPYSIGN(n, opNo);
		case ISD.FP_TO_SINT, ISD.FP_TO_UINT, ISD.LROUND, ISD.LLROUND, ISD.LRINT, ISD.LLRINT:
			r = PromoteFloatOpUnaryOp(n, opNo);
		case ISD.AssertNoFPClass:
			r = PromoteFloatOpAssertNoFPClass(n, opNo);
		case ISD.FP_TO_SINT_SAT, ISD.FP_TO_UINT_SAT:
			r = PromoteFloatOpFPTOXINTSAT(n, opNo);
		case ISD.FP_EXTEND:
			r = PromoteFloatOpFPEXTEND(n, opNo);
		case ISD.STRICT_FP_EXTEND:
			r = PromoteFloatOpSTRICTFPEXTEND(n, opNo);
		case ISD.SELECT_CC:
			r = PromoteFloatOpSELECTCC(n, opNo);
		case ISD.SETCC:
			r = PromoteFloatOpSETCC(n, opNo);
		case ISD.STORE:
			r = PromoteFloatOpSTORE(n, opNo);
		case ISD.ATOMIC_STORE:
			r = PromoteFloatOpATOMICSTORE(n, opNo);
		default:
			CodeGenError.Fatal("Do not know how to promote this operator's operand!");
		}
		// clang-format on
		if (r.mNode != null)
			ReplaceValueWith(SDValue(n, 0), r);
		return false;
	}

	SDValue PromoteFloatOpBITCAST(SDNode n, int opNo)
	{
		let op = n[0];
		let opVT = op.mNode.GetType(0);
		let promoted = GetPromotedFloat(n[0]);
		let promotedVT = promoted.mNode.GetType(0);
		// Convert the promoted float value to the desired IVT.
		let ivt = EVT.Integer(opVT.Bits);
		let convert = mDAG.GetNode(GetPromotionOpcode(promotedVT, opVT), n, ivt, promoted);
		// The final result type might not be an scalar so we need a bitcast. The
		// bitcast will be further legalized if needed.
		return mDAG.GetBitcast(n.GetType(0), convert);
	}

	SDValue PromoteFloatOpFAKEUSE(SDNode n, int opNo)
	{
		let op = GetPromotedFloat(n[opNo]);
		return mDAG.GetNode(n.mOpcode, n, MVT.Other, n[0], op);
	}

	/// Promote Operand 1 of FCOPYSIGN.  Operand 0 ought to be handled by
	/// PromoteFloatRes_FCOPYSIGN.
	SDValue PromoteFloatOpFCOPYSIGN(SDNode n, int opNo)
	{
		let op1 = GetPromotedFloat(n[1]);
		return mDAG.GetNode(n.mOpcode, n, n.GetType(0), n[0], op1);
	}

	/// Convert the promoted float value to the desired integer type
	SDValue PromoteFloatOpUnaryOp(SDNode n, int opNo)
	{
		let op = GetPromotedFloat(n[0]);
		return mDAG.GetNode(n.mOpcode, n, n.GetType(0), op);
	}

	/// Convert the promoted float value to the desired integer type
	SDValue PromoteFloatOpAssertNoFPClass(SDNode n, int opNo) => GetPromotedFloat(n[0]);

	SDValue PromoteFloatOpFPTOXINTSAT(SDNode n, int opNo)
	{
		let op = GetPromotedFloat(n[0]);
		return mDAG.GetNode(n.mOpcode, n, n.GetType(0), op, n[1]);
	}

	SDValue PromoteFloatOpFPEXTEND(SDNode n, int opNo)
	{
		let op = GetPromotedFloat(n[0]);
		let type = n.GetType(0);
		// Desired VT is same as promoted type.  Use promoted float directly.
		if (type == op.mNode.GetType(0))
			return op;
		// Else, extend the promoted float value to the desired VT.
		return mDAG.GetNode(ISD.FP_EXTEND, n, type, op);
	}

	SDValue PromoteFloatOpSTRICTFPEXTEND(SDNode n, int opNo)
	{
		let op = GetPromotedFloat(n[1]);
		let type = n.GetType(0);
		// Desired VT is same as promoted type.  Use promoted float directly.
		if (type == op.mNode.GetType(0))
		{
			ReplaceValueWith(SDValue(n, 1), n[0]);
			return op;
		}
		// Else, extend the promoted float value to the desired VT.
		let res = mDAG.GetNode(ISD.STRICT_FP_EXTEND, n, n.mTypes, n[0], op);
		ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
		return res;
	}

	/// Promote the float operands used for comparison.  The true- and false-
	/// operands have the same type as the result and are promoted, if needed, by
	/// PromoteFloatRes_SELECT_CC
	SDValue PromoteFloatOpSELECTCC(SDNode n, int opNo)
	{
		let lhs = GetPromotedFloat(n[0]);
		let rhs = GetPromotedFloat(n[1]);
		return mDAG.GetNode(ISD.SELECT_CC, n, n.GetType(0), lhs, rhs, n[2], n[3], n[4]);
	}

	/// Construct a SETCC that compares the promoted values and sets the conditional
	/// code.
	SDValue PromoteFloatOpSETCC(SDNode n, int opNo)
	{
		let type = n.GetType(0);
		let op0 = GetPromotedFloat(n[0]);
		let op1 = GetPromotedFloat(n[1]);
		let ccCode = ((CondCodeSDNode)n[2].mNode).mCondition;
		return mDAG.GetSetCC(n, type, op0, op1, ccCode);
	}

	/// Lower the promoted Float down to the integer value of same size and construct
	/// a STORE of the integer value.
	SDValue PromoteFloatOpSTORE(SDNode n, int opNo)
	{
		let st = (StoreSDNode)n;
		let val = st.Val;
		SDLoc loc = n;
		let promoted = GetPromotedFloat(val);
		let type = st[1].Type;
		let ivt = EVT.Integer(type.Bits);
		SDValue newVal = default;
		newVal = mDAG.GetNode(GetPromotionOpcode(promoted.Type, type), loc, ivt, promoted);
		return mDAG.GetStore(st.Chain, loc, newVal, st.BasePtr, st.mMMO);
	}

	SDValue PromoteFloatOpATOMICSTORE(SDNode n, int opNo)
	{
		let st = (AtomicSDNode)n;
		let val = st.Val;
		SDLoc loc = n;
		let promoted = GetPromotedFloat(val);
		let type = st[1].Type;
		let ivt = EVT.Integer(type.Bits);
		let newVal = mDAG.GetNode(GetPromotionOpcode(promoted.Type, type), loc, ivt, promoted);
		return mDAG.GetAtomic(ISD.ATOMIC_STORE, loc, ivt, st.Chain, newVal, st.BasePtr, st.mMMO);
	}

	///  Float Result Promotion
	void PromoteFloatResult(SDNode n, int resNo)
	{
		SDValue r = default;
		// See if the target wants to custom expand this node.
		if (CustomLowerNode(n, n.GetType(resNo), true))
			return;
		switch (n.mOpcode)
		{
		case ISD.BITCAST:
			r = PromoteFloatResBITCAST(n);
		case ISD.FREEZE:
			r = PromoteFloatResFREEZE(n);
		case ISD.ConstantFP:
			r = PromoteFloatResConstantFP(n);
		case ISD.EXTRACT_VECTOR_ELT:
			r = PromoteFloatResEXTRACTVECTORELT(n);
		case ISD.FCOPYSIGN:
			r = PromoteFloatResFCOPYSIGN(n);
		// Unary FP Operations
		case ISD.FABS, ISD.FACOS, ISD.FASIN, ISD.FATAN, ISD.FCBRT, ISD.FCEIL, ISD.FCOS, ISD.FCOSH, ISD.FEXP, ISD.FEXP2, ISD.FEXP10, ISD.FFLOOR, ISD.FLOG,
			ISD.FLOG2, ISD.FLOG10, ISD.FNEARBYINT, ISD.FNEG, ISD.FRINT, ISD.FROUND, ISD.FROUNDEVEN, ISD.FSIN, ISD.FSINH, ISD.FSQRT, ISD.FTRUNC, ISD.FTAN,
			ISD.FTANH, ISD.FCANONICALIZE:
			r = PromoteFloatResUnaryOp(n);
		case ISD.AssertNoFPClass:
			r = PromoteFloatResAssertNoFPClass(n);
		// Binary FP Operations
		case ISD.FADD, ISD.FDIV, ISD.FMAXIMUM, ISD.FMINIMUM, ISD.FMAXIMUMNUM, ISD.FMINIMUMNUM, ISD.FMAXNUM, ISD.FMINNUM, ISD.FMAXNUM_IEEE, ISD.FMINNUM_IEEE,
			ISD.FMUL, ISD.FPOW, ISD.FATAN2, ISD.FREM, ISD.FSUB:
			r = PromoteFloatResBinOp(n);
		case ISD.FMA, ISD.FMAD:
			r = PromoteFloatResFMAD(n);
		case ISD.FPOWI, ISD.FLDEXP:
			r = PromoteFloatResExpOp(n);
		case ISD.FFREXP:
			r = PromoteFloatResFFREXP(n);
		case ISD.FMODF, ISD.FSINCOS, ISD.FSINCOSPI:
			r = PromoteFloatResUnaryWithTwoFPResults(n);
		case ISD.FP_ROUND:
			r = PromoteFloatResFPROUND(n);
		case ISD.STRICT_FP_ROUND:
			r = PromoteFloatResSTRICTFPROUND(n);
		case ISD.LOAD:
			r = PromoteFloatResLOAD(n);
		case ISD.ATOMIC_LOAD:
			r = PromoteFloatResATOMICLOAD(n);
		case ISD.SELECT:
			r = PromoteFloatResSELECT(n);
		case ISD.SELECT_CC:
			r = PromoteFloatResSELECTCC(n);
		case ISD.SINT_TO_FP, ISD.UINT_TO_FP:
			r = PromoteFloatResXINTTOFP(n);
		case ISD.POISON, ISD.UNDEF:
			r = PromoteFloatResUNDEF(n);
		case ISD.ATOMIC_SWAP:
			r = BitcastToIntATOMICSWAP(n);
		case ISD.VECREDUCE_FADD, ISD.VECREDUCE_FMUL, ISD.VECREDUCE_FMIN, ISD.VECREDUCE_FMAX, ISD.VECREDUCE_FMAXIMUM, ISD.VECREDUCE_FMINIMUM:
			r = PromoteFloatResVECREDUCE(n);
		case ISD.VECREDUCE_SEQ_FADD, ISD.VECREDUCE_SEQ_FMUL:
			r = PromoteFloatResVECREDUCESEQ(n);
		// These opcodes cannot appear if promotion of FP16 is done in the backend
		// instead of Clang
		default:
			CodeGenError.Fatal("Do not know how to promote this operator's result!");
		}
		if (r.mNode != null)
			SetPromotedFloat(SDValue(n, resNo), r);
	}

	/// Bitcast from i16 to f16:  convert the i16 to a f32 value instead.
	/// At this point, it is not possible to determine if the bitcast value is
	/// eventually stored to memory or promoted to f32 or promoted to a floating
	/// point at a higher precision.  Some of these cases are handled by FP_EXTEND,
	/// STORE promotion handlers.
	SDValue PromoteFloatResBITCAST(SDNode n)
	{
		let type = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(type);
		// Input type isn't guaranteed to be a scalar int so bitcast if not. The
		// bitcast will be legalized further if necessary.
		let ivt = EVT.Integer(n[0].Type.Bits);
		let cast = mDAG.GetBitcast(ivt, n[0]);
		return mDAG.GetNode(GetPromotionOpcode(type, nvt), n, nvt, cast);
	}

	SDValue PromoteFloatResFREEZE(SDNode n)
	{
		let type = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(type);
		// Input type isn't guaranteed to be a scalar int so bitcast if not. The
		// bitcast will be legalized further if necessary.
		let ivt = EVT.Integer(n[0].Type.Bits);
		let cast = mDAG.GetBitcast(ivt, n[0]);
		return mDAG.GetNode(GetPromotionOpcode(type, nvt), n, nvt, mDAG.GetFreeze(cast));
	}

	SDValue PromoteFloatResConstantFP(SDNode n)
	{
		let cfpNode = (ConstantFPSDNode)n;
		let type = n.GetType(0);
		SDLoc loc = n;
		// Get the (bit-cast) APInt of the APFloat and build an integer constant
		let ivt = EVT.Integer(type.Bits);
		let c = mDAG.GetConstant(cfpNode.APFValue.mBits, loc, ivt);
		// Convert the Constant to the desired FP type
		// FIXME We might be able to do the conversion during compilation and get rid
		// of it from the object code
		let nvt = mTLI.GetTypeToTransformTo(type);
		return mDAG.GetNode(GetPromotionOpcode(type, nvt), loc, nvt, c);
	}

	/// If the Index operand is a constant, try to redirect the extract operation to
	/// the correct legalized vector.  If not, bit-convert the input vector to
	/// equivalent integer vector.  Extract the element as an (bit-cast) integer
	/// value and convert it to the promoted type.
	SDValue PromoteFloatResEXTRACTVECTORELT(SDNode n)
	{
		SDLoc loc = n;
		// If the index is constant, try to extract the value from the legalized
		// vector type.
		if (n[1].mNode is ConstantSDNode)
		{
			var vec = n[0];
			let idx = n[1];
			let vecVT = vec.mNode.GetType(0);
			let eltVT = vecVT.Scalar;
			let idxVal = idx.mNode.AsZExtValue;
			switch (GetTypeAction(vecVT))
			{
			case .ScalarizeVector:
				let res = GetScalarizedVector(n[0]);
				ReplaceValueWith(SDValue(n, 0), res);
				return default;
			case .WidenVector:
				vec = GetWidenedVector(vec);
				let res = mDAG.GetNode(n.mOpcode, loc, eltVT, vec, idx);
				ReplaceValueWith(SDValue(n, 0), res);
				return default;
			case .SplitVector:
				SDValue lo = default;
				SDValue hi = default;
				GetSplitVector(vec, ref lo, ref hi);
				uint64 loElts = (uint64)lo.Type.Count;
				SDValue res = default;
				if (idxVal < loElts)
					res = mDAG.GetNode(n.mOpcode, loc, eltVT, lo, idx);
				else
					res = mDAG.GetNode(n.mOpcode, loc, eltVT, hi, mDAG.GetConstant(idxVal - loElts, loc, idx.Type));
				ReplaceValueWith(SDValue(n, 0), res);
				return default;
			default:
				break;
			}
		}
		// Bit-convert the input vector to the equivalent integer vector
		let newOp = BitConvertVectorToIntegerVector(n[0]);
		let ivt = newOp.Type.Scalar;
		// Extract the element as an (bit-cast) integer value
		let newVal = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, ivt, newOp, n[1]);
		// Convert the element to the desired FP type
		let type = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(type);
		return mDAG.GetNode(GetPromotionOpcode(type, nvt), n, nvt, newVal);
	}

	/// FCOPYSIGN(X, Y) returns the value of X with the sign of Y.  If the result
	/// needs promotion, so does the argument X.  Note that Y, if needed, will be
	/// handled during operand promotion.
	SDValue PromoteFloatResFCOPYSIGN(SDNode n)
	{
		let type = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(type);
		let op0 = GetPromotedFloat(n[0]);
		let op1 = n[1];
		return mDAG.GetNode(n.mOpcode, n, nvt, op0, op1);
	}

	/// Unary operation where the result and the operand have PromoteFloat type
	/// action.  Construct a new SDNode with the promoted float value of the old
	/// operand.
	SDValue PromoteFloatResUnaryOp(SDNode n)
	{
		let type = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(type);
		let op = GetPromotedFloat(n[0]);
		return mDAG.GetNode(n.mOpcode, n, nvt, op);
	}

	/// Unary operation with a more non-float operand where the result and the
	/// operand have PromoteFloat type action.  Construct a new SDNode with the
	/// promoted float value of the old operand.
	SDValue PromoteFloatResAssertNoFPClass(SDNode n) => GetPromotedFloat(n[0]);

	/// Binary operations where the result and both operands have PromoteFloat type
	/// action.  Construct a new SDNode with the promoted float values of the old
	/// operands.
	SDValue PromoteFloatResBinOp(SDNode n)
	{
		let type = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(type);
		let op0 = GetPromotedFloat(n[0]);
		let op1 = GetPromotedFloat(n[1]);
		return mDAG.GetNode(n.mOpcode, n, nvt, op0, op1, n.mFlags);
	}

	SDValue PromoteFloatResFMAD(SDNode n)
	{
		let type = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(type);
		let op0 = GetPromotedFloat(n[0]);
		let op1 = GetPromotedFloat(n[1]);
		let op2 = GetPromotedFloat(n[2]);
		return mDAG.GetNode(n.mOpcode, n, nvt, op0, op1, op2);
	}

	/// Promote the Float (first) operand and retain the Integer (second) operand
	SDValue PromoteFloatResExpOp(SDNode n)
	{
		let type = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(type);
		let op0 = GetPromotedFloat(n[0]);
		let op1 = n[1];
		return mDAG.GetNode(n.mOpcode, n, nvt, op0, op1);
	}

	SDValue PromoteFloatResFFREXP(SDNode n)
	{
		let type = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(type);
		let op = GetPromotedFloat(n[0]);
		let res = mDAG.GetNode(n.mOpcode, n, mDAG.GetVTList(nvt, n.GetType(1)), op);
		ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
		return res;
	}

	SDValue PromoteFloatResUnaryWithTwoFPResults(SDNode n)
	{
		let type = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(type);
		let op = GetPromotedFloat(n[0]);
		let res = mDAG.GetNode(n.mOpcode, n, mDAG.GetVTList(nvt, nvt), op);
		let numValues = n.NumValues;
		for (int resNum = 0; resNum < numValues; resNum++)
			SetPromotedFloat(SDValue(n, resNum), res.GetValue(resNum));
		return default;
	}

	/// Explicit operation to reduce precision.  Reduce the value to half precision
	/// and promote it back to the legal type.
	SDValue PromoteFloatResFPROUND(SDNode n)
	{
		SDLoc loc = n;
		let op = n[0];
		let type = n.GetType(0);
		let opVT = op.mNode.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		let ivt = EVT.Integer(type.Bits);
		// Round promoted float to desired precision
		let round = mDAG.GetNode(GetPromotionOpcode(opVT, type), loc, ivt, op);
		// Promote it back to the legal output type
		return mDAG.GetNode(GetPromotionOpcode(type, nvt), loc, nvt, round);
	}

	/// Explicit operation to reduce precision.  Reduce the value to half precision
	/// and promote it back to the legal type.
	SDValue PromoteFloatResSTRICTFPROUND(SDNode n)
	{
		SDLoc loc = n;
		let chain = n[0];
		let op = n[1];
		let type = n.GetType(0);
		let opVT = op.mNode.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(n.GetType(0));
		let ivt = EVT.Integer(type.Bits);
		// Round promoted float to desired precision
		let round = mDAG.GetNode(GetPromotionOpcodeStrict(opVT, type), loc, mDAG.GetVTList(ivt, MVT.Other), chain, op);
		// Promote it back to the legal output type
		let res = mDAG.GetNode(GetPromotionOpcodeStrict(type, nvt), loc, mDAG.GetVTList(nvt, MVT.Other), round.GetValue(1), round);
		ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
		return res;
	}

	SDValue PromoteFloatResLOAD(SDNode n)
	{
		let l = (LoadSDNode)n;
		let type = n.GetType(0);
		// Load the value as an integer value with the same number of bits.
		let ivt = EVT.Integer(type.Bits);
		let newL = mDAG.GetLoad(l.AddressingMode, l.ExtensionType, ivt, n, l.Chain, l.BasePtr, l.Offset, l.PointerInfo, ivt, l.BaseAlign, l.mMMO.mFlags,
			l.AAInfo);
		// Legalize the chain result by replacing uses of the old value chain with the
		// new one
		ReplaceValueWith(SDValue(n, 1), newL.GetValue(1));
		// Convert the integer value to the desired FP type
		let nvt = mTLI.GetTypeToTransformTo(type);
		return mDAG.GetNode(GetPromotionOpcode(type, nvt), n, nvt, newL);
	}

	SDValue PromoteFloatResATOMICLOAD(SDNode n)
	{
		let am = (AtomicSDNode)n;
		let type = am.GetType(0);
		// Load the value as an integer value with the same number of bits.
		let ivt = EVT.Integer(type.Bits);
		let newL = mDAG.GetAtomic(ISD.ATOMIC_LOAD, n, ivt, mDAG.GetVTList(ivt, MVT.Other), SDValue[?](am.Chain, am.BasePtr), am.mMMO);
		// Legalize the chain result by replacing uses of the old value chain with the
		// new one
		ReplaceValueWith(SDValue(n, 1), newL.GetValue(1));
		// Convert the integer value to the desired FP type
		let nvt = mTLI.GetTypeToTransformTo(type);
		return mDAG.GetNode(GetPromotionOpcode(type, ivt), n, nvt, newL);
	}

	/// Construct a new SELECT node with the promoted true- and false- values.
	SDValue PromoteFloatResSELECT(SDNode n)
	{
		let trueVal = GetPromotedFloat(n[1]);
		let falseVal = GetPromotedFloat(n[2]);
		return mDAG.GetNode(ISD.SELECT, n, trueVal.mNode.GetType(0), n[0], trueVal, falseVal);
	}

	/// Construct a new SELECT_CC node with the promoted true- and false- values.
	/// The operands used for comparison are promoted by PromoteFloatOp_SELECT_CC.
	SDValue PromoteFloatResSELECTCC(SDNode n)
	{
		let trueVal = GetPromotedFloat(n[2]);
		let falseVal = GetPromotedFloat(n[3]);
		return mDAG.GetNode(ISD.SELECT_CC, n, trueVal.mNode.GetType(0), n[0], n[1], trueVal, falseVal, n[4]);
	}

	/// Construct a SDNode that transforms the SINT or UINT operand to the promoted
	/// float type.
	SDValue PromoteFloatResXINTTOFP(SDNode n)
	{
		SDLoc loc = n;
		let type = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(type);
		let nv = mDAG.GetNode(n.mOpcode, loc, nvt, n[0]);
		// Round the value to the desired precision (that of the source type).
		return mDAG.GetNode(ISD.FP_EXTEND, loc, nvt, mDAG.GetNode(ISD.FP_ROUND, loc, type, nv, mDAG.GetIntPtrConstant(0, loc, true)));
	}

	SDValue PromoteFloatResUNDEF(SDNode n) => mDAG.GetUndef(mTLI.GetTypeToTransformTo(n.GetType(0)));

	SDValue PromoteFloatResVECREDUCE(SDNode n)
	{
		// Expand and promote recursively.
		// TODO: This is non-optimal, but dealing with the concurrently happening
		// vector-legalization is non-trivial. We could do something similar to
		// PromoteFloatRes_EXTRACT_VECTOR_ELT here.
		ReplaceValueWith(SDValue(n, 0), mTLI.ExpandVecReduce(n, mDAG));
		return default;
	}

	SDValue PromoteFloatResVECREDUCESEQ(SDNode n)
	{
		ReplaceValueWith(SDValue(n, 0), mTLI.ExpandVecReduceSeq(n, mDAG));
		return default;
	}

	SDValue BitcastToIntATOMICSWAP(SDNode n)
	{
		let type = n.GetType(0);
		let am = (AtomicSDNode)n;
		SDLoc sl = n;
		let castVal = BitConvertToInteger(am.Val);
		let castVT = castVal.Type;
		let newAtomic = mDAG.GetAtomic(ISD.ATOMIC_SWAP, sl, castVT, mDAG.GetVTList(castVT, MVT.Other), SDValue[?](am.Chain, am.BasePtr, castVal), am.mMMO);
		var result = newAtomic;
		if (GetTypeAction(type) == .PromoteFloat)
		{
			let nfpvt = mTLI.GetTypeToTransformTo(type);
			result = mDAG.GetNode(GetPromotionOpcode(type, nfpvt), sl, nfpvt, newAtomic);
		}
		// Legalize the chain result by replacing uses of the old value chain with the
		// new one
		ReplaceValueWith(SDValue(n, 1), newAtomic.GetValue(1));
		return result;
	}

	///  Half Result Soft Promotion
	void SoftPromoteHalfResult(SDNode n, int resNo)
	{
		SDValue r = default;
		// See if the target wants to custom expand this node.
		if (CustomLowerNode(n, n.GetType(resNo), true))
			return;
		switch (n.mOpcode)
		{
		case ISD.ARITH_FENCE:
			r = SoftPromoteHalfResARITHFENCE(n);
		case ISD.BITCAST:
			r = SoftPromoteHalfResBITCAST(n);
		case ISD.ConstantFP:
			r = SoftPromoteHalfResConstantFP(n);
		case ISD.EXTRACT_VECTOR_ELT:
			r = SoftPromoteHalfResEXTRACTVECTORELT(n);
		case ISD.FCOPYSIGN:
			r = SoftPromoteHalfResFCOPYSIGN(n);
		case ISD.STRICT_FP_ROUND, ISD.FP_ROUND:
			r = SoftPromoteHalfResFPROUND(n);
		// Unary FP Operations
		case ISD.FACOS, ISD.FASIN, ISD.FATAN, ISD.FCBRT, ISD.FCEIL, ISD.FCOS, ISD.FCOSH, ISD.FEXP, ISD.FEXP2, ISD.FEXP10, ISD.FFLOOR, ISD.FLOG, ISD.FLOG2,
			ISD.FLOG10, ISD.FNEARBYINT, ISD.FREEZE, ISD.FRINT, ISD.FROUND, ISD.FROUNDEVEN, ISD.FSIN, ISD.FSINH, ISD.FSQRT, ISD.FTRUNC, ISD.FTAN, ISD.FTANH,
			ISD.FCANONICALIZE:
			r = SoftPromoteHalfResUnaryOp(n);
		case ISD.FABS:
			r = SoftPromoteHalfResFABS(n);
		case ISD.FNEG:
			r = SoftPromoteHalfResFNEG(n);
		case ISD.AssertNoFPClass:
			r = SoftPromoteHalfResAssertNoFPClass(n);
		// Binary FP Operations
		case ISD.FADD, ISD.FDIV, ISD.FMAXIMUM, ISD.FMINIMUM, ISD.FMAXIMUMNUM, ISD.FMINIMUMNUM, ISD.FMAXNUM, ISD.FMINNUM, ISD.FMUL, ISD.FPOW, ISD.FATAN2,
			ISD.FREM, ISD.FSUB:
			r = SoftPromoteHalfResBinOp(n);
		case ISD.FMA, ISD.FMAD:
			r = SoftPromoteHalfResFMAD(n);
		case ISD.FPOWI, ISD.FLDEXP:
			r = SoftPromoteHalfResExpOp(n);
		case ISD.FFREXP:
			r = SoftPromoteHalfResFFREXP(n);
		case ISD.FMODF, ISD.FSINCOS, ISD.FSINCOSPI:
			r = SoftPromoteHalfResUnaryWithTwoFPResults(n);
		case ISD.LOAD:
			r = SoftPromoteHalfResLOAD(n);
		case ISD.ATOMIC_LOAD:
			r = SoftPromoteHalfResATOMICLOAD(n);
		case ISD.SELECT:
			r = SoftPromoteHalfResSELECT(n);
		case ISD.SELECT_CC:
			r = SoftPromoteHalfResSELECTCC(n);
		case ISD.STRICT_SINT_TO_FP, ISD.STRICT_UINT_TO_FP, ISD.SINT_TO_FP, ISD.UINT_TO_FP:
			r = SoftPromoteHalfResXINTTOFP(n);
		case ISD.POISON, ISD.UNDEF:
			r = SoftPromoteHalfResUNDEF(n);
		case ISD.ATOMIC_SWAP:
			r = BitcastToIntATOMICSWAP(n);
		case ISD.VECREDUCE_FADD, ISD.VECREDUCE_FMUL, ISD.VECREDUCE_FMIN, ISD.VECREDUCE_FMAX, ISD.VECREDUCE_FMAXIMUM, ISD.VECREDUCE_FMINIMUM:
			r = SoftPromoteHalfResVECREDUCE(n);
		case ISD.VECREDUCE_SEQ_FADD, ISD.VECREDUCE_SEQ_FMUL:
			r = SoftPromoteHalfResVECREDUCESEQ(n);
		default:
			CodeGenError.Fatal("Do not know how to soft promote this operator's result!");
		}
		if (r.mNode != null)
			SetSoftPromotedHalf(SDValue(n, resNo), r);
	}

	SDValue SoftPromoteHalfResARITHFENCE(SDNode n) => mDAG.GetNode(ISD.ARITH_FENCE, n, MVT.i16, BitConvertToInteger(n[0]));

	SDValue SoftPromoteHalfResBITCAST(SDNode n) => BitConvertToInteger(n[0]);

	SDValue SoftPromoteHalfResConstantFP(SDNode n)
	{
		let cn = (ConstantFPSDNode)n;
		// Get the (bit-cast) APInt of the APFloat and build an integer constant
		return mDAG.GetConstant(cn.APFValue.mBits, cn, MVT.i16);
	}

	SDValue SoftPromoteHalfResEXTRACTVECTORELT(SDNode n)
	{
		let newOp = BitConvertVectorToIntegerVector(n[0]);
		return mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, n, newOp.Type.Scalar, newOp, n[1]);
	}

	SDValue SoftPromoteHalfResFCOPYSIGN(SDNode n)
	{
		var lhs = GetSoftPromotedHalf(n[0]);
		let rhs = BitConvertToInteger(n[1]);
		SDLoc loc = n;
		let lvt = lhs.Type;
		let rvt = rhs.Type;
		int lSize = lvt.Bits;
		int rSize = rvt.Bits;
		// First get the sign bit of second operand.
		var signBit = mDAG.GetNode(ISD.SHL, loc, rvt, mDAG.GetConstant(1, loc, rvt), mDAG.GetConstant((uint64)(rSize - 1), loc, mTLI.GetShiftAmountTy(rvt,
			mDAG.mDataLayout)));
		signBit = mDAG.GetNode(ISD.AND, loc, rvt, rhs, signBit);
		// Shift right or sign-extend it if the two operands have different types.
		int sizeDiff = rvt.Bits - lvt.Bits;
		if (sizeDiff > 0)
		{
			signBit = mDAG.GetNode(ISD.SRL, loc, rvt, signBit, mDAG.GetConstant((uint64)sizeDiff, loc, mTLI.GetShiftAmountTy(signBit.Type, mDAG.mDataLayout)));
			signBit = mDAG.GetNode(ISD.TRUNCATE, loc, lvt, signBit);
		}
		else if (sizeDiff < 0)
		{
			signBit = mDAG.GetNode(ISD.ANY_EXTEND, loc, lvt, signBit);
			signBit = mDAG.GetNode(ISD.SHL, loc, lvt, signBit, mDAG.GetConstant((uint64)-sizeDiff, loc, mTLI.GetShiftAmountTy(signBit.Type, mDAG.mDataLayout)));
		}
		// Clear the sign bit of the first operand.
		var mask = mDAG.GetNode(ISD.SHL, loc, lvt, mDAG.GetConstant(1, loc, lvt), mDAG.GetConstant((uint64)(lSize - 1), loc, mTLI.GetShiftAmountTy(lvt,
			mDAG.mDataLayout)));
		mask = mDAG.GetNode(ISD.SUB, loc, lvt, mask, mDAG.GetConstant(1, loc, lvt));
		lhs = mDAG.GetNode(ISD.AND, loc, lvt, lhs, mask);
		// Or the value with the sign bit.
		return mDAG.GetNode(ISD.OR, loc, lvt, lhs, signBit);
	}

	SDValue SoftPromoteHalfResFMAD(SDNode n)
	{
		let ovt = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(ovt);
		var op0 = GetSoftPromotedHalf(n[0]);
		var op1 = GetSoftPromotedHalf(n[1]);
		var op2 = GetSoftPromotedHalf(n[2]);
		let flags = n.mFlags;
		SDLoc loc = n;
		// Promote to the larger FP type.
		let promotionOpcode = GetPromotionOpcode(ovt, nvt);
		op0 = mDAG.GetNode(promotionOpcode, loc, nvt, op0);
		op1 = mDAG.GetNode(promotionOpcode, loc, nvt, op1);
		op2 = mDAG.GetNode(promotionOpcode, loc, nvt, op2);
		SDValue res = default;
		if (ovt == MVT.f16)
		{
			// If f16 fma is not natively supported, the value must be promoted to an
			// f64 (and not to f32!) to prevent double rounding issues.
			let a64 = mDAG.GetNode(ISD.FP_EXTEND, loc, MVT.f64, op0, flags);
			let b64 = mDAG.GetNode(ISD.FP_EXTEND, loc, MVT.f64, op1, flags);
			let c64 = mDAG.GetNode(ISD.FP_EXTEND, loc, MVT.f64, op2, flags);
			// Prefer a wide FMA node if available; otherwise expand to mul+add.
			SDValue wideRes = default;
			if (mTLI.IsFMAFasterThanFMulAndFAdd(mDAG.mMF, MVT.f64))
				wideRes = mDAG.GetNode(ISD.FMA, loc, MVT.f64, a64, b64, c64, flags);
			else
			{
				let mul = mDAG.GetNode(ISD.FMUL, loc, MVT.f64, a64, b64, flags);
				wideRes = mDAG.GetNode(ISD.FADD, loc, MVT.f64, mul, c64, flags);
			}
			return mDAG.GetNode(GetPromotionOpcode(MVT.f64, ovt), loc, MVT.i16, wideRes);
		}
		res = mDAG.GetNode(n.mOpcode, loc, nvt, op0, op1, op2, flags);
		return mDAG.GetNode(GetPromotionOpcode(nvt, ovt), loc, MVT.i16, res);
	}

	SDValue SoftPromoteHalfResExpOp(SDNode n)
	{
		let ovt = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(ovt);
		var op0 = GetSoftPromotedHalf(n[0]);
		let op1 = n[1];
		SDLoc loc = n;
		// Promote to the larger FP type.
		op0 = mDAG.GetNode(GetPromotionOpcode(ovt, nvt), loc, nvt, op0);
		let res = mDAG.GetNode(n.mOpcode, loc, nvt, op0, op1);
		// Convert back to FP16 as an integer.
		return mDAG.GetNode(GetPromotionOpcode(nvt, ovt), loc, MVT.i16, res);
	}

	SDValue SoftPromoteHalfResFFREXP(SDNode n)
	{
		let ovt = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(ovt);
		var op = GetSoftPromotedHalf(n[0]);
		SDLoc loc = n;
		// Promote to the larger FP type.
		op = mDAG.GetNode(GetPromotionOpcode(ovt, nvt), loc, nvt, op);
		let res = mDAG.GetNode(n.mOpcode, loc, mDAG.GetVTList(nvt, n.GetType(1)), op);
		ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
		// Convert back to FP16 as an integer.
		return mDAG.GetNode(GetPromotionOpcode(nvt, ovt), loc, MVT.i16, res);
	}

	SDValue SoftPromoteHalfResUnaryWithTwoFPResults(SDNode n)
	{
		let ovt = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(ovt);
		var op = GetSoftPromotedHalf(n[0]);
		SDLoc loc = n;
		// Promote to the larger FP type.
		op = mDAG.GetNode(GetPromotionOpcode(ovt, nvt), loc, nvt, op);
		let res = mDAG.GetNode(n.mOpcode, loc, mDAG.GetVTList(nvt, nvt), op);
		// Convert back to FP16 as an integer.
		let truncate = GetPromotionOpcode(nvt, ovt);
		let numValues = n.NumValues;
		for (int resNum = 0; resNum < numValues; resNum++)
		{
			let trunc = mDAG.GetNode(truncate, loc, MVT.i16, res.GetValue(resNum));
			SetSoftPromotedHalf(SDValue(n, resNum), trunc);
		}
		return default;
	}

	SDValue SoftPromoteHalfResFPROUND(SDNode n)
	{
		let rvt = n.GetType(0);
		let isStrict = n.IsStrictFPOpcode;
		var op = n[isStrict ? 1 : 0];
		let svt = op.Type;
		// If the input type needs to be softened, do that now so that call lowering
		// will see the f16 type.
		if (GetTypeAction(svt) == .SoftenFloat)
		{
			let lc = RTLIB.GetFPRound(svt, rvt);
			let chain = isStrict ? n[0] : SDValue();
			op = GetSoftenedFloat(op);
			MakeLibCallOptions callOptions = default;
			EVT[?] softTypes = .(svt);
			callOptions.SetTypesBeforeSoften(softTypes, rvt);
			let tmp = mTLI.MakeLibCall(mDAG, lc, rvt, op, callOptions, n, chain);
			if (isStrict)
				ReplaceValueWith(SDValue(n, 1), tmp.chain);
			return mDAG.GetNode(ISD.BITCAST, n, MVT.i16, tmp.result);
		}
		if (isStrict)
		{
			let res = mDAG.GetNode(GetPromotionOpcodeStrict(svt, rvt), n, EVT[?](MVT.i16, MVT.Other), SDValue[?](n[0], op));
			ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
			return res;
		}
		return mDAG.GetNode(GetPromotionOpcode(svt, rvt), n, MVT.i16, n[0]);
	}

	SDValue SoftPromoteHalfResLOAD(SDNode n)
	{
		let l = (LoadSDNode)n;
		// Load the value as an integer value with the same number of bits.
		let newL = mDAG.GetLoad(l.AddressingMode, l.ExtensionType, MVT.i16, n, l.Chain, l.BasePtr, l.Offset, l.PointerInfo, MVT.i16, l.BaseAlign,
			l.mMMO.mFlags, l.AAInfo);
		// Legalize the chain result by replacing uses of the old value chain with the
		// new one
		ReplaceValueWith(SDValue(n, 1), newL.GetValue(1));
		return newL;
	}

	SDValue SoftPromoteHalfResATOMICLOAD(SDNode n)
	{
		let am = (AtomicSDNode)n;
		// Load the value as an integer value with the same number of bits.
		let newL = mDAG.GetAtomic(ISD.ATOMIC_LOAD, n, MVT.i16, mDAG.GetVTList(MVT.i16, MVT.Other), SDValue[?](am.Chain, am.BasePtr), am.mMMO);
		// Legalize the chain result by replacing uses of the old value chain with the
		// new one
		ReplaceValueWith(SDValue(n, 1), newL.GetValue(1));
		return newL;
	}

	SDValue SoftPromoteHalfResSELECT(SDNode n)
	{
		let op1 = GetSoftPromotedHalf(n[1]);
		let op2 = GetSoftPromotedHalf(n[2]);
		return mDAG.GetSelect(n, op1.Type, n[0], op1, op2);
	}

	SDValue SoftPromoteHalfResSELECTCC(SDNode n)
	{
		let op2 = GetSoftPromotedHalf(n[2]);
		let op3 = GetSoftPromotedHalf(n[3]);
		return mDAG.GetNode(ISD.SELECT_CC, n, op2.Type, n[0], n[1], op2, op3, n[4]);
	}

	SDValue SoftPromoteHalfResXINTTOFP(SDNode n)
	{
		let ovt = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(ovt);
		SDLoc loc = n;
		if (n.IsStrictFPOpcode)
		{
			var op = mDAG.GetNode(n.mOpcode, loc, mDAG.GetVTList(nvt, MVT.Other), SDValue[?](n[0], n[1]));
			op = mDAG.GetNode(GetPromotionOpcodeStrict(nvt, ovt), loc, EVT[?](MVT.i16, MVT.Other), SDValue[?](op.GetValue(1), op));
			ReplaceValueWith(SDValue(n, 1), op.GetValue(1));
			return op;
		}
		let res = mDAG.GetNode(n.mOpcode, loc, nvt, n[0]);
		// Round the value to the softened type.
		return mDAG.GetNode(GetPromotionOpcode(nvt, ovt), loc, MVT.i16, res);
	}

	SDValue SoftPromoteHalfResUNDEF(SDNode n) => mDAG.GetUndef(MVT.i16);

	SDValue SoftPromoteHalfResUnaryOp(SDNode n)
	{
		let ovt = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(ovt);
		var op = GetSoftPromotedHalf(n[0]);
		SDLoc loc = n;
		// Promote to the larger FP type.
		op = mDAG.GetNode(GetPromotionOpcode(ovt, nvt), loc, nvt, op);
		let res = mDAG.GetNode(n.mOpcode, loc, nvt, op);
		// Convert back to FP16 as an integer.
		return mDAG.GetNode(GetPromotionOpcode(nvt, ovt), loc, MVT.i16, res);
	}

	SDValue SoftPromoteHalfResFABS(SDNode n)
	{
		let op = GetSoftPromotedHalf(n[0]);
		SDLoc loc = n;
		// Clear the sign bit.
		return mDAG.GetNode(ISD.AND, loc, MVT.i16, op, mDAG.GetConstant(0x7fff, loc, MVT.i16));
	}

	SDValue SoftPromoteHalfResFNEG(SDNode n)
	{
		let op = GetSoftPromotedHalf(n[0]);
		SDLoc loc = n;
		// Invert the sign bit.
		return mDAG.GetNode(ISD.XOR, loc, MVT.i16, op, mDAG.GetConstant(0x8000, loc, MVT.i16));
	}

	SDValue SoftPromoteHalfResAssertNoFPClass(SDNode n) => GetSoftPromotedHalf(n[0]);

	SDValue SoftPromoteHalfResBinOp(SDNode n)
	{
		let ovt = n.GetType(0);
		let nvt = mTLI.GetTypeToTransformTo(ovt);
		var op0 = GetSoftPromotedHalf(n[0]);
		var op1 = GetSoftPromotedHalf(n[1]);
		SDLoc loc = n;
		// Promote to the larger FP type.
		let promotionOpcode = GetPromotionOpcode(ovt, nvt);
		op0 = mDAG.GetNode(promotionOpcode, loc, nvt, op0);
		op1 = mDAG.GetNode(promotionOpcode, loc, nvt, op1);
		let res = mDAG.GetNode(n.mOpcode, loc, nvt, op0, op1);
		// Convert back to FP16 as an integer.
		return mDAG.GetNode(GetPromotionOpcode(nvt, ovt), loc, MVT.i16, res);
	}

	SDValue SoftPromoteHalfResVECREDUCE(SDNode n)
	{
		// Expand and soften recursively.
		ReplaceValueWith(SDValue(n, 0), mTLI.ExpandVecReduce(n, mDAG));
		return default;
	}

	SDValue SoftPromoteHalfResVECREDUCESEQ(SDNode n)
	{
		// Expand and soften.
		ReplaceValueWith(SDValue(n, 0), mTLI.ExpandVecReduceSeq(n, mDAG));
		return default;
	}

	///  Half Operand Soft Promotion
	bool SoftPromoteHalfOperand(SDNode n, int opNo)
	{
		SDValue res = default;
		if (CustomLowerNode(n, n[opNo].Type, false))
			return false;
		// Nodes that use a promotion-requiring floating point operand, but doesn't
		// produce a soft promotion-requiring floating point result, need to be
		// legalized to use the soft promoted float operand.  Nodes that produce at
		// least one soft promotion-requiring floating point result have their
		// operands legalized as a part of PromoteFloatResult.
		switch (n.mOpcode)
		{
		case ISD.BITCAST:
			res = SoftPromoteHalfOpBITCAST(n);
		case ISD.FAKE_USE:
			res = SoftPromoteHalfOpFAKEUSE(n, opNo);
		case ISD.FCOPYSIGN:
			res = SoftPromoteHalfOpFCOPYSIGN(n, opNo);
		case ISD.FP_TO_SINT, ISD.FP_TO_UINT, ISD.STRICT_FP_TO_SINT, ISD.STRICT_FP_TO_UINT, ISD.LLRINT, ISD.LLROUND, ISD.LRINT, ISD.LROUND, ISD.STRICT_LLRINT,
			ISD.STRICT_LLROUND, ISD.STRICT_LRINT, ISD.STRICT_LROUND:
			res = SoftPromoteHalfOpOp0WithStrict(n);
		case ISD.FP_TO_SINT_SAT, ISD.FP_TO_UINT_SAT:
			res = SoftPromoteHalfOpFPTOXINTSAT(n);
		case ISD.STRICT_FP_EXTEND, ISD.FP_EXTEND:
			res = SoftPromoteHalfOpFPEXTEND(n);
		case ISD.SELECT_CC:
			res = SoftPromoteHalfOpSELECTCC(n, opNo);
		case ISD.BR_CC:
			res = SoftPromoteHalfOpBRCC(n);
		case ISD.SETCC:
			res = SoftPromoteHalfOpSETCC(n);
		case ISD.STORE:
			res = SoftPromoteHalfOpSTORE(n, opNo);
		case ISD.ATOMIC_STORE:
			res = SoftPromoteHalfOpATOMICSTORE(n, opNo);
		case ISD.STACKMAP:
			res = SoftPromoteHalfOpSTACKMAP(n, opNo);
		case ISD.PATCHPOINT:
			res = SoftPromoteHalfOpPATCHPOINT(n, opNo);
		default:
			CodeGenError.Fatal("Do not know how to soft promote this operator's operand!");
		}
		if (res.mNode == null)
			return false;
		ReplaceValueWith(SDValue(n, 0), res);
		return false;
	}

	SDValue SoftPromoteHalfOpBITCAST(SDNode n)
	{
		let op0 = GetSoftPromotedHalf(n[0]);
		return mDAG.GetNode(ISD.BITCAST, n, n.GetType(0), op0);
	}

	SDValue SoftPromoteHalfOpFAKEUSE(SDNode n, int opNo)
	{
		let op = GetSoftPromotedHalf(n[opNo]);
		return mDAG.GetNode(n.mOpcode, n, MVT.Other, n[0], op);
	}

	SDValue SoftPromoteHalfOpFCOPYSIGN(SDNode n, int opNo)
	{
		var op1 = n[1];
		let rvt = op1.Type;
		SDLoc loc = n;
		let nvt = mTLI.GetTypeToTransformTo(op1.Type);
		op1 = GetSoftPromotedHalf(op1);
		op1 = mDAG.GetNode(GetPromotionOpcode(rvt, nvt), loc, nvt, op1);
		return mDAG.GetNode(n.mOpcode, loc, n.GetType(0), n[0], op1);
	}

	SDValue SoftPromoteHalfOpFPEXTEND(SDNode n)
	{
		let rvt = n.GetType(0);
		let isStrict = n.IsStrictFPOpcode;
		var op = n[isStrict ? 1 : 0];
		let svt = op.Type;
		op = GetSoftPromotedHalf(n[isStrict ? 1 : 0]);
		if (isStrict)
		{
			let res = mDAG.GetNode(GetPromotionOpcodeStrict(svt, rvt), n, EVT[?](rvt, MVT.Other), SDValue[?](n[0], op));
			ReplaceValueWith(SDValue(n, 1), res.GetValue(1));
			ReplaceValueWith(SDValue(n, 0), res);
			return default;
		}
		return mDAG.GetNode(GetPromotionOpcode(svt, rvt), n, rvt, op);
	}

	SDValue SoftPromoteHalfOpOp0WithStrict(SDNode n)
	{
		let rvt = n.GetType(0);
		let isStrict = n.IsStrictFPOpcode;
		var op = n[isStrict ? 1 : 0];
		let svt = op.Type;
		SDLoc loc = n;
		let nvt = mTLI.GetTypeToTransformTo(svt);
		op = GetSoftPromotedHalf(op);
		if (isStrict)
		{
			op = mDAG.GetNode(GetPromotionOpcodeStrict(svt, rvt), loc, EVT[?](nvt, MVT.Other), SDValue[?](n[0], op));
			op = mDAG.GetNode(n.mOpcode, loc, mDAG.GetVTList(rvt, MVT.Other), SDValue[?](op.GetValue(1), op));
			ReplaceValueWith(SDValue(n, 1), op.GetValue(1));
			ReplaceValueWith(SDValue(n, 0), op);
			return default;
		}
		let res = mDAG.GetNode(GetPromotionOpcode(svt, rvt), loc, nvt, op);
		return mDAG.GetNode(n.mOpcode, loc, rvt, res);
	}

	SDValue SoftPromoteHalfOpFPTOXINTSAT(SDNode n)
	{
		let rvt = n.GetType(0);
		var op = n[0];
		let svt = op.Type;
		SDLoc loc = n;
		let nvt = mTLI.GetTypeToTransformTo(op.Type);
		op = GetSoftPromotedHalf(op);
		let res = mDAG.GetNode(GetPromotionOpcode(svt, rvt), loc, nvt, op);
		return mDAG.GetNode(n.mOpcode, loc, n.GetType(0), res, n[1]);
	}

	SDValue SoftPromoteHalfOpBRCC(SDNode n)
	{
		// ISD::BR_CC node: chain(0), condcode(1), LHS(2), RHS(3), dest(4)
		// The comparison operands (LHS, RHS) are soft-promoted halfs.
		var op0 = n[2];
		var op1 = n[3];
		SDLoc loc = n;
		let svt = op0.Type;
		let nvt = mTLI.GetTypeToTransformTo(svt);
		// Get the soft-promoted i16 values
		op0 = GetSoftPromotedHalf(op0);
		op1 = GetSoftPromotedHalf(op1);
		// Promote both comparison operands to the larger FP type.
		int32 promotionOpcode = GetPromotionOpcode(svt, nvt);
		op0 = mDAG.GetNode(promotionOpcode, loc, nvt, op0);
		op1 = mDAG.GetNode(promotionOpcode, loc, nvt, op1);
		// Create a new BR_CC node with promoted operands
		return mDAG.GetNode(ISD.BR_CC, loc, MVT.Other, n[0], n[1], op0, op1, n[4]);
	}

	SDValue SoftPromoteHalfOpSELECTCC(SDNode n, int opNo)
	{
		var op0 = n[0];
		var op1 = n[1];
		SDLoc loc = n;
		let svt = op0.Type;
		let nvt = mTLI.GetTypeToTransformTo(svt);
		op0 = GetSoftPromotedHalf(op0);
		op1 = GetSoftPromotedHalf(op1);
		// Promote to the larger FP type.
		let promotionOpcode = GetPromotionOpcode(svt, nvt);
		op0 = mDAG.GetNode(promotionOpcode, loc, nvt, op0);
		op1 = mDAG.GetNode(promotionOpcode, loc, nvt, op1);
		return mDAG.GetNode(ISD.SELECT_CC, n, n.GetType(0), op0, op1, n[2], n[3], n[4]);
	}

	SDValue SoftPromoteHalfOpSETCC(SDNode n)
	{
		var op0 = n[0];
		var op1 = n[1];
		let ccCode = ((CondCodeSDNode)n[2].mNode).mCondition;
		SDLoc loc = n;
		let svt = op0.Type;
		let nvt = mTLI.GetTypeToTransformTo(op0.Type);
		op0 = GetSoftPromotedHalf(op0);
		op1 = GetSoftPromotedHalf(op1);
		// Promote to the larger FP type.
		let promotionOpcode = GetPromotionOpcode(svt, nvt);
		op0 = mDAG.GetNode(promotionOpcode, loc, nvt, op0);
		op1 = mDAG.GetNode(promotionOpcode, loc, nvt, op1);
		return mDAG.GetSetCC(n, n.GetType(0), op0, op1, ccCode);
	}

	SDValue SoftPromoteHalfOpSTORE(SDNode n, int opNo)
	{
		let st = (StoreSDNode)n;
		let val = st.Val;
		SDLoc loc = n;
		let promoted = GetSoftPromotedHalf(val);
		return mDAG.GetStore(st.Chain, loc, promoted, st.BasePtr, st.mMMO);
	}

	SDValue SoftPromoteHalfOpATOMICSTORE(SDNode n, int opNo)
	{
		let st = (AtomicSDNode)n;
		let val = st.Val;
		SDLoc loc = n;
		let promoted = GetSoftPromotedHalf(val);
		return mDAG.GetAtomic(ISD.ATOMIC_STORE, loc, promoted.Type, st.Chain, promoted, st.BasePtr, st.mMMO);
	}

	SDValue SoftPromoteHalfOpSTACKMAP(SDNode n, int opNo)
	{
		// Because the first two arguments are guaranteed legal.
		let newOps = scope List<SDValue>(n.Operands);
		let op = n[opNo];
		newOps[opNo] = GetSoftPromotedHalf(op);
		let newNode = mDAG.GetNode(n.mOpcode, n, n.mTypes, newOps);
		for (int resNum < n.NumValues)
			ReplaceValueWith(SDValue(n, resNum), newNode.GetValue(resNum));
		return default;
		// Signal that we replaced the node ourselves.
	}

	SDValue SoftPromoteHalfOpPATCHPOINT(SDNode n, int opNo)
	{
		let newOps = scope List<SDValue>(n.Operands);
		let op = n[opNo];
		newOps[opNo] = GetSoftPromotedHalf(op);
		let newNode = mDAG.GetNode(n.mOpcode, n, n.mTypes, newOps);
		for (int resNum < n.NumValues)
			ReplaceValueWith(SDValue(n, resNum), newNode.GetValue(resNum));
		return default;
		// Signal that we replaced the node ourselves.
	}
}
