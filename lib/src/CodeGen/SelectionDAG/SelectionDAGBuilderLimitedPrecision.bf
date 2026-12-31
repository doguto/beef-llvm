// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the expansions for -limit-float-precision in llvm/lib/CodeGen/SelectionDAG/SelectionDAGBuilder.cpp
using System;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// Polynomials in place of calls of exponential functions and logarithms of floats, exact to 6, 12 or 18 bits.
extension SelectionDAGBuilder
{
	bool LimitsPrecision(SDValue value) => (value.Type == MVT.f32) && (CodeGenTuning.sLimitFloatPrecision > 0) && (CodeGenTuning.sLimitFloatPrecision <= 18);

	SDValue GetF32Constant(uint32 bits, SDLoc loc) => mDAG.GetConstantFP(APFloat(.Single, APInt(32, bits)), loc, MVT.f32);

	/// Every step adds or subtracts a constant, and multiplies with x unless it is the last. The first factor of x is coefficient.
	SDValue EvaluatePolynomial(SDValue x, SDLoc loc, uint32 coefficient, params (int32 mOpcode, uint32 mConstant)[] steps)
	{
		var result = mDAG.GetNode(ISD.FMUL, loc, MVT.f32, x, GetF32Constant(coefficient, loc));
		for (int i < steps.Count)
		{
			if (i != 0)
				result = mDAG.GetNode(ISD.FMUL, loc, MVT.f32, result, x);
			result = mDAG.GetNode(steps[i].mOpcode, loc, MVT.f32, result, GetF32Constant(steps[i].mConstant, loc));
		}
		return result;
	}

	/// The integral part of value ends up in the exponent, a polynomial is for the rest.
	SDValue GetLimitedPrecisionExp2(SDValue value, SDLoc loc)
	{
		let integer = mDAG.GetNode(ISD.FP_TO_SINT, loc, MVT.i32, value);
		let x = mDAG.GetNode(ISD.FSUB, loc, MVT.f32, value, mDAG.GetNode(ISD.SINT_TO_FP, loc, MVT.f32, integer));
		let exponent = mDAG.GetNode(ISD.SHL, loc, MVT.i32, integer, mDAG.GetShiftAmountConstant((uint64)23, MVT.i32, loc));
		SDValue power;
		if (CodeGenTuning.sLimitFloatPrecision <= 6)
			power = EvaluatePolynomial(x, loc, 0x3e814304, (ISD.FADD, 0x3f3c50c8), (ISD.FADD, 0x3f7f5e7e));
		else if (CodeGenTuning.sLimitFloatPrecision <= 12)
			power = EvaluatePolynomial(x, loc, 0x3da235e3, (ISD.FADD, 0x3e65b8f3), (ISD.FADD, 0x3f324b07), (ISD.FADD, 0x3f7ff8fd));
		else
		{
			power = EvaluatePolynomial(x, loc, 0x3924b03e, (ISD.FADD, 0x3ab24b87), (ISD.FADD, 0x3c1d8c17), (ISD.FADD, 0x3d634a1d), (ISD.FADD, 0x3e75fe14),
				(ISD.FADD, 0x3f317234), (ISD.FADD, 0x3f800000));
		}
		let bits = mDAG.GetNode(ISD.BITCAST, loc, MVT.i32, power);
		return mDAG.GetNode(ISD.BITCAST, loc, MVT.f32, mDAG.GetNode(ISD.ADD, loc, MVT.i32, bits, exponent));
	}

	/// The exponent of the float with these bits, as a float.
	SDValue GetExponent(SDValue bits, SDLoc loc)
	{
		let masked = mDAG.GetNode(ISD.AND, loc, MVT.i32, bits, mDAG.GetConstant((uint64)0x7f800000, loc, MVT.i32));
		let shifted = mDAG.GetNode(ISD.SRL, loc, MVT.i32, masked, mDAG.GetShiftAmountConstant((uint64)23, MVT.i32, loc));
		let exponent = mDAG.GetNode(ISD.SUB, loc, MVT.i32, shifted, mDAG.GetConstant((uint64)127, loc, MVT.i32));
		return mDAG.GetNode(ISD.SINT_TO_FP, loc, MVT.f32, exponent);
	}

	/// The significand of the float with these bits, from 1 to 2.
	SDValue GetSignificand(SDValue bits, SDLoc loc)
	{
		let masked = mDAG.GetNode(ISD.AND, loc, MVT.i32, bits, mDAG.GetConstant((uint64)0x007fffff, loc, MVT.i32));
		let one = mDAG.GetNode(ISD.OR, loc, MVT.i32, masked, mDAG.GetConstant((uint64)0x3f800000, loc, MVT.i32));
		return mDAG.GetNode(ISD.BITCAST, loc, MVT.f32, one);
	}

	SDValue ExpandExp(SDLoc loc, SDValue value, SDNodeFlags flags)
	{
		if (!LimitsPrecision(value))
			return mDAG.GetNode(ISD.FEXP, loc, value.Type, value, flags);
		// log2(e)
		return GetLimitedPrecisionExp2(mDAG.GetNode(ISD.FMUL, loc, MVT.f32, value, GetF32Constant(0x3fb8aa3b, loc)), loc);
	}

	SDValue ExpandExp2(SDLoc loc, SDValue value, SDNodeFlags flags) => LimitsPrecision(value) ? GetLimitedPrecisionExp2(value, loc) :
		mDAG.GetNode(ISD.FEXP2, loc, value.Type, value, flags);

	/// Only powers of 10 have an expansion.
	SDValue ExpandPow(SDLoc loc, SDValue lhs, SDValue rhs, SDNodeFlags flags)
	{
		if (LimitsPrecision(lhs) && (rhs.Type == MVT.f32))
		{
			let constant = lhs.mNode as ConstantFPSDNode;
			// log2(10)
			if ((constant != null) && constant.IsExactlyValue(10.0))
				return GetLimitedPrecisionExp2(mDAG.GetNode(ISD.FMUL, loc, MVT.f32, rhs, GetF32Constant(0x40549a78, loc)), loc);
		}
		return mDAG.GetNode(ISD.FPOW, loc, lhs.Type, lhs, rhs, flags);
	}

	SDValue ExpandLog(SDLoc loc, SDValue value, SDNodeFlags flags)
	{
		if (!LimitsPrecision(value))
			return mDAG.GetNode(ISD.FLOG, loc, value.Type, value, flags);
		let bits = mDAG.GetNode(ISD.BITCAST, loc, MVT.i32, value);
		// ln(2)
		let exponent = mDAG.GetNode(ISD.FMUL, loc, MVT.f32, GetExponent(bits, loc), GetF32Constant(0x3f317218, loc));
		let x = GetSignificand(bits, loc);
		SDValue mantissa;
		if (CodeGenTuning.sLimitFloatPrecision <= 6)
			mantissa = EvaluatePolynomial(x, loc, 0xbe74c456, (ISD.FADD, 0x3fb3a2b1), (ISD.FSUB, 0x3f949a29));
		else if (CodeGenTuning.sLimitFloatPrecision <= 12)
			mantissa = EvaluatePolynomial(x, loc, 0xbd67b6d6, (ISD.FADD, 0x3ee4f4b8), (ISD.FSUB, 0x3fbc278b), (ISD.FADD, 0x40348e95), (ISD.FSUB, 0x3fdef31a));
		else
		{
			mantissa = EvaluatePolynomial(x, loc, 0xbc91e5ac, (ISD.FADD, 0x3e4350aa), (ISD.FSUB, 0x3f60d3e3), (ISD.FADD, 0x4011cdf0), (ISD.FSUB, 0x406cfd1c),
				(ISD.FADD, 0x408797cb), (ISD.FSUB, 0x4006dcab));
		}
		return mDAG.GetNode(ISD.FADD, loc, MVT.f32, exponent, mantissa);
	}

	SDValue ExpandLog2(SDLoc loc, SDValue value, SDNodeFlags flags)
	{
		if (!LimitsPrecision(value))
			return mDAG.GetNode(ISD.FLOG2, loc, value.Type, value, flags);
		let bits = mDAG.GetNode(ISD.BITCAST, loc, MVT.i32, value);
		let exponent = GetExponent(bits, loc);
		let x = GetSignificand(bits, loc);
		SDValue mantissa;
		if (CodeGenTuning.sLimitFloatPrecision <= 6)
			mantissa = EvaluatePolynomial(x, loc, 0xbeb08fe0, (ISD.FADD, 0x40019463), (ISD.FSUB, 0x3fd6633d));
		else if (CodeGenTuning.sLimitFloatPrecision <= 12)
			mantissa = EvaluatePolynomial(x, loc, 0xbda7262e, (ISD.FADD, 0x3f25280b), (ISD.FSUB, 0x4007b923), (ISD.FADD, 0x40823e2f), (ISD.FSUB, 0x4020d29c));
		else
		{
			mantissa = EvaluatePolynomial(x, loc, 0xbcd2769e, (ISD.FADD, 0x3e8ce0b9), (ISD.FSUB, 0x3fa22ae7), (ISD.FADD, 0x40525723), (ISD.FSUB, 0x40aaf200),
				(ISD.FADD, 0x40c39dad), (ISD.FSUB, 0x4042902c));
		}
		return mDAG.GetNode(ISD.FADD, loc, MVT.f32, exponent, mantissa);
	}

	SDValue ExpandLog10(SDLoc loc, SDValue value, SDNodeFlags flags)
	{
		if (!LimitsPrecision(value))
			return mDAG.GetNode(ISD.FLOG10, loc, value.Type, value, flags);
		let bits = mDAG.GetNode(ISD.BITCAST, loc, MVT.i32, value);
		// log10(2)
		let exponent = mDAG.GetNode(ISD.FMUL, loc, MVT.f32, GetExponent(bits, loc), GetF32Constant(0x3e9a209a, loc));
		let x = GetSignificand(bits, loc);
		SDValue mantissa;
		if (CodeGenTuning.sLimitFloatPrecision <= 6)
			mantissa = EvaluatePolynomial(x, loc, 0xbdd49a13, (ISD.FADD, 0x3f1c0789), (ISD.FSUB, 0x3f011300));
		else if (CodeGenTuning.sLimitFloatPrecision <= 12)
			mantissa = EvaluatePolynomial(x, loc, 0x3d431f31, (ISD.FSUB, 0x3ea21fb2), (ISD.FADD, 0x3f6ae232), (ISD.FSUB, 0x3f25f7c3));
		else
		{
			mantissa = EvaluatePolynomial(x, loc, 0x3c5d51ce, (ISD.FSUB, 0x3e00685a), (ISD.FADD, 0x3efb6798), (ISD.FSUB, 0x3f88d192), (ISD.FADD, 0x3fc4316c),
				(ISD.FSUB, 0x3f57ce70));
		}
		return mDAG.GetNode(ISD.FADD, loc, MVT.f32, exponent, mantissa);
	}
}
