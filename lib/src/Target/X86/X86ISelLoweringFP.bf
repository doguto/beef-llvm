// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (floating-point conversions, horizontal sums and signs)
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
	/// This is based on the TargetLowering::expandFP_TO_INT_SAT implementation,
	/// but making use of X86 specifics to produce better instruction sequences.
	/// There are three types involved here: SrcVT is the source floating point
	/// type, DstVT is the type of the result, and TmpVT is the result of the
	/// intermediate FP_TO_*INT operation we'll use (which may be a promotion of
	/// DstVT).
	/// This code is only for floats and doubles. Fall back to generic code for
	/// anything else.
	/// Promote result of FP_TO_*INT to at least 32 bits.
	/// Promote conversions to unsigned 32-bit to 64-bit, because it will allow
	/// us to use a native signed conversion instead.
	/// If the saturation width is smaller than the size of the temporary result,
	/// we can always use signed conversion, which is native.
	/// Determine minimum and maximum integer values and their corresponding
	/// floating-point values.
	/// If the integer bounds are exactly representable as floats, emit a
	/// min+max+fptoi sequence. Otherwise use comparisons and selects.
	/// Clamp by MinFloat from below. If Src is NaN, propagate NaN.
	/// Clamp by MaxFloat from above. If Src is NaN, propagate NaN.
	/// Convert clamped value to integer.
	/// NaN will become INDVAL, with the top bit set and the rest zero.
	/// Truncation will discard the top bit, resulting in zero.
	/// Clamp by MinFloat from below. If Src is NaN, the result is MinFloat.
	/// Clamp by MaxFloat from above. NaN cannot occur.
	/// Convert clamped value to integer.
	/// In the unsigned case we're done, because we mapped NaN to MinFloat,
	/// which is zero.
	/// Otherwise, select zero if Src is NaN.
	/// Result of direct conversion, which may be selected away.
	/// NaN will become INDVAL, with the top bit set and the rest zero.
	/// Truncation will discard the top bit, resulting in zero.
	/// For signed conversions where we saturate to the same size as the
	/// result type of the fptoi instructions, INDVAL coincides with integer
	/// minimum, so we don't need to explicitly check it.
	/// If Src ULT MinFloat, select MinInt. In particular, this also selects
	/// MinInt if Src is NaN.
	/// If Src OGT MaxFloat, select MaxInt.
	/// In the unsigned case we are done, because we mapped NaN to MinInt, which
	/// is already zero. The promoted case was already handled above.
	/// Otherwise, select 0 if Src is NaN.
	SDValue LowerFPEXTEND(SDValue op, SelectionDAG dag)
	{
		let isStrict = op.mNode.IsStrictFPOpcode;
		SDLoc loc = op;
		let type = op.SimpleType;
		var chain = isStrict ? op[0] : SDValue();
		var inValue = op[isStrict ? 1 : 0];
		let svt = inValue.SimpleType;
		// Let f16->f80 get lowered to a libcall, except for darwin, where we should
		// lower it to an fp_extend via f32 (as only f16<>f32 libcalls are available)
		if ((type == MVT.f128) || ((svt == MVT.f16) && (type == MVT.f80) && !mSubtarget.IsTargetDarwin))
			return default;
		if (((svt == MVT.v8f16) && mSubtarget.HasF16C) || ((svt == MVT.v16f16) && mSubtarget.UseAVX512Regs))
			return op;
		if (svt == MVT.f16)
		{
			if (mSubtarget.HasFP16)
				return op;
			if (type != MVT.f32)
			{
				if (isStrict)
				{
					return dag.GetNode(ISD.STRICT_FP_EXTEND, loc, EVT[?](type, MVT.Other), SDValue[?](chain, dag.GetNode(ISD.STRICT_FP_EXTEND, loc, EVT[?](MVT.f32,
						MVT.Other), SDValue[?](chain, inValue))));
				}
				return dag.GetNode(ISD.FP_EXTEND, loc, type, dag.GetNode(ISD.FP_EXTEND, loc, MVT.f32, inValue));
			}
			if (!mSubtarget.HasF16C)
			{
				if (!mSubtarget.IsTargetDarwin)
					return default;
				// Need a libcall, but ABI for f16 is soft-float on MacOS.
				let cli = scope CallLoweringInfo(dag);
				chain = isStrict ? op[0] : dag.EntryNode;
				inValue = dag.GetBitcast(MVT.i16, inValue);
								var entry = ArgListEntry(inValue, EVT(MVT.i16).GetType(dag.mContext));
				entry.mIsSExt = false;
				entry.mIsZExt = true;
				cli.mArgs.Add(entry);
				let callee = dag.GetExternalSymbol(GetLibcallName(RTLIB.FPEXT_F16_F32), GetPointerTy(dag.mDataLayout));
				cli.mLoc = loc;
				cli.mChain = chain;
				cli.SetLibCallee(CallingConv.cC, EVT(type).GetType(dag.mContext), callee);
				SDValue res = default;
				(res, chain) = LowerCallTo(cli);
				if (isStrict)
					res = dag.GetMergeValues(SDValue[?](res, chain), loc);
				return res;
			}
			inValue = dag.GetBitcast(MVT.i16, inValue);
			SDValue res = default;
			if (isStrict)
			{
				inValue = dag.GetNode(ISD.INSERT_VECTOR_ELT, loc, MVT.v8i16, GetZeroVector(MVT.v8i16, mSubtarget, dag, loc), inValue, dag.GetVectorIdxConstant(0, loc));
				res = dag.GetNode(X86ISD.STRICT_CVTPH2PS, loc, EVT[?](MVT.v4f32, MVT.Other), SDValue[?](chain, inValue));
				chain = res.GetValue(1);
			}
			else
			{
				inValue = dag.GetNode(ISD.ANY_EXTEND, loc, MVT.i32, inValue);
				inValue = dag.GetNode(ISD.INSERT_VECTOR_ELT, loc, MVT.v4i32, dag.GetUndef(MVT.v4i32), inValue, dag.GetVectorIdxConstant(0, loc));
				inValue = dag.GetBitcast(MVT.v8i16, inValue);
				res = dag.GetNode(X86ISD.CVTPH2PS, loc, MVT.v4f32, inValue, dag.GetTargetConstant(4, loc, MVT.i32));
			}
			res = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, MVT.f32, res, dag.GetVectorIdxConstant(0, loc));
			if (isStrict)
				return dag.GetMergeValues(SDValue[?](res, chain), loc);
			return res;
		}
		if (!svt.IsVector || (svt.Scalar == MVT.bf16))
			return op;
		if (svt.Scalar == MVT.f16)
		{
			if (mSubtarget.HasFP16 && IsTypeLegal(svt))
				return op;
			if (svt == MVT.v2f16)
				inValue = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v4f16, inValue, dag.GetUndef(MVT.v2f16));
			let res = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v8f16, inValue, dag.GetUndef(MVT.v4f16));
			if (isStrict)
				return dag.GetNode(X86ISD.STRICT_VFPEXT, loc, EVT[?](type, MVT.Other), SDValue[?](op.mNode[0], res));
			return dag.GetNode(X86ISD.VFPEXT, loc, type, res);
		}
		else if ((type == MVT.v4f64) || (type == MVT.v8f64))
			return op;
		let res = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v4f32, inValue, dag.GetUndef(svt));
		if (isStrict)
			return dag.GetNode(X86ISD.STRICT_VFPEXT, loc, EVT[?](type, MVT.Other), SDValue[?](op.mNode[0], res));
		return dag.GetNode(X86ISD.VFPEXT, loc, type, res);
	}

	SDValue LowerFPROUND(SDValue op, SelectionDAG dag)
	{
		let isStrict = op.mNode.IsStrictFPOpcode;
		SDLoc loc = op;
		var chain = isStrict ? op[0] : SDValue();
		let inValue = op[isStrict ? 1 : 0];
		let type = op.SimpleType;
		let svt = inValue.SimpleType;
		if ((svt == MVT.f128) || ((type == MVT.f16) && (svt == MVT.f80)))
			return default;
		if ((type == MVT.f16) && ((svt == MVT.f64) || (svt == MVT.f32)) && !mSubtarget.HasFP16 && ((svt == MVT.f64) || !mSubtarget.HasF16C))
		{
			if (!mSubtarget.IsTargetDarwin)
				return default;
			// We need a libcall but the ABI for f16 libcalls on MacOS is soft.
			let cli = scope CallLoweringInfo(dag);
			chain = isStrict ? op[0] : dag.EntryNode;
						var entry = ArgListEntry(inValue, EVT(svt).GetType(dag.mContext));
			entry.mIsSExt = false;
			entry.mIsZExt = true;
			cli.mArgs.Add(entry);
			let callee = dag.GetExternalSymbol(GetLibcallName((svt == MVT.f64) ? RTLIB.FPROUND_F64_F16 : RTLIB.FPROUND_F32_F16), GetPointerTy(dag.mDataLayout));
			cli.mLoc = loc;
			cli.mChain = chain;
			cli.SetLibCallee(CallingConv.cC, EVT(MVT.i16).GetType(dag.mContext), callee);
			SDValue res = default;
			(res, chain) = LowerCallTo(cli);
			res = dag.GetBitcast(MVT.f16, res);
			if (isStrict)
				res = dag.GetMergeValues(SDValue[?](res, chain), loc);
			return res;
		}
		if (type.Scalar == MVT.bf16)
		{
			if ((svt.Scalar == MVT.f32) && ((mSubtarget.HasBF16 && mSubtarget.HasVLX) || mSubtarget.HasAVXNECONVERT))
				return op;
			return default;
		}
		if ((type.Scalar == MVT.f16) && !mSubtarget.HasFP16)
		{
			if (!mSubtarget.HasF16C || (svt.Scalar != MVT.f32))
				return default;
			if (type.IsVector)
				return op;
			SDValue res = default;
			let rnd = dag.GetTargetConstant(X86.CUR_DIRECTION, loc, MVT.i32);
			if (isStrict)
			{
				res = dag.GetNode(ISD.INSERT_VECTOR_ELT, loc, MVT.v4f32, dag.GetConstantFP(0, loc, MVT.v4f32), inValue, dag.GetVectorIdxConstant(0, loc));
				res = dag.GetNode(X86ISD.STRICT_CVTPS2PH, loc, EVT[?](MVT.v8i16, MVT.Other), SDValue[?](chain, res, rnd));
				chain = res.GetValue(1);
			}
			else
			{
				// FIXME: Should we use zeros for upper elements for non-strict?
				res = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v4f32, inValue);
				res = dag.GetNode(X86ISD.CVTPS2PH, loc, MVT.v8i16, res, rnd);
			}
			res = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, MVT.i16, res, dag.GetVectorIdxConstant(0, loc));
			res = dag.GetBitcast(MVT.f16, res);
			if (isStrict)
				return dag.GetMergeValues(SDValue[?](res, chain), loc);
			return res;
		}
		return op;
	}

	static SDValue LowerFP16TOFP(SDValue op, SelectionDAG dag)
	{
		let isStrict = op.mNode.IsStrictFPOpcode;
		let src = op[isStrict ? 1 : 0];
		SDLoc loc = op;
		var res = dag.GetNode(ISD.INSERT_VECTOR_ELT, loc, MVT.v8i16, dag.GetConstant(0, loc, MVT.v8i16), src, dag.GetVectorIdxConstant(0, loc));
		SDValue chain = default;
		if (isStrict)
		{
			res = dag.GetNode(X86ISD.STRICT_CVTPH2PS, loc, EVT[?](MVT.v4f32, MVT.Other), SDValue[?](op[0], res));
			chain = res.GetValue(1);
		}
		else
			res = dag.GetNode(X86ISD.CVTPH2PS, loc, MVT.v4f32, res);
		res = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, MVT.f32, res, dag.GetVectorIdxConstant(0, loc));
		if (isStrict)
			return dag.GetMergeValues(SDValue[?](res, chain), loc);
		return res;
	}

	static SDValue LowerFPTOFP16(SDValue op, SelectionDAG dag)
	{
		let isStrict = op.mNode.IsStrictFPOpcode;
		let src = op[isStrict ? 1 : 0];
		SDLoc loc = op;
		SDValue res = default;
		SDValue chain = default;
		if (isStrict)
		{
			res = dag.GetNode(ISD.INSERT_VECTOR_ELT, loc, MVT.v4f32, dag.GetConstantFP(0, loc, MVT.v4f32), src, dag.GetVectorIdxConstant(0, loc));
			res = dag.GetNode(X86ISD.STRICT_CVTPS2PH, loc, EVT[?](MVT.v8i16, MVT.Other), SDValue[?](op[0], res, dag.GetTargetConstant(4, loc, MVT.i32)));
			chain = res.GetValue(1);
		}
		else
		{
			// FIXME: Should we use zeros for upper elements for non-strict?
			res = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v4f32, src);
			res = dag.GetNode(X86ISD.CVTPS2PH, loc, MVT.v8i16, res, dag.GetTargetConstant(4, loc, MVT.i32));
		}
		res = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, MVT.i16, res, dag.GetVectorIdxConstant(0, loc));
		if (isStrict)
			return dag.GetMergeValues(SDValue[?](res, chain), loc);
		return res;
	}

	SDValue LowerFPTOBF16(SDValue op, SelectionDAG dag)
	{
		SDLoc loc = op;
		let svt = op[0].SimpleType;
		if ((svt == MVT.f32) && ((mSubtarget.HasBF16 && mSubtarget.HasVLX) || mSubtarget.HasAVXNECONVERT))
		{
			SDValue res = default;
			res = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v4f32, op[0]);
			res = dag.GetNode(X86ISD.CVTNEPS2BF16, loc, MVT.v8bf16, res);
			res = dag.GetBitcast(MVT.v8i16, res);
			return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, MVT.i16, res, dag.GetVectorIdxConstant(0, loc));
		}
		MakeLibCallOptions callOptions = default;
		let lc = RTLIB.GetFPRound(svt, MVT.bf16);
		let res = MakeLibCall(dag, lc, MVT.f16, op[0], callOptions, loc).result;
		return dag.GetBitcast(MVT.i16, res);
	}

	/// Depending on uarch and/or optimizing for size, we might prefer to use a
	/// vector operation in place of the typical scalar operation.
	static SDValue LowerAddSubToHorizontalOp(SDValue op, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		// If both operands have other uses, this is probably not profitable.
		let lhs = op[0];
		let rhs = op[1];
		if (!lhs.HasOneUse && !rhs.HasOneUse)
			return op;
		// FP horizontal add/sub were added with SSE3. Integer with SSSE3.
		let isFP = op.SimpleType.IsFloatingPoint;
		if (isFP && !subtarget.HasSSE3)
			return op;
		if (!isFP && !subtarget.HasSSSE3)
			return op;
		// Extract from a common vector.
		if ((lhs.Opcode != ISD.EXTRACT_VECTOR_ELT) || (rhs.Opcode != ISD.EXTRACT_VECTOR_ELT) || (lhs[0] != rhs[0]) || !(lhs[1].mNode is ConstantSDNode) ||
			!(rhs[1].mNode is ConstantSDNode) || !ShouldUseHorizontalOp(true, dag, subtarget))
			return op;
		// Allow commuted 'hadd' ops.
		// TODO: Allow commuted (f)sub by negating the result of (F)HSUB?
		int32 hOpcode = 0;
		switch (op.Opcode)
		{
		// clang-format off
		case ISD.ADD:
			hOpcode = X86ISD.HADD;
		case ISD.SUB:
			hOpcode = X86ISD.HSUB;
		case ISD.FADD:
			hOpcode = X86ISD.FHADD;
		case ISD.FSUB:
			hOpcode = X86ISD.FHSUB;
		default:
			Runtime.FatalError("Trying to lower unsupported opcode to horizontal op");
		// clang-format on
		}
		int lExtIndex = (int)lhs.GetConstantOperand(1);
		int rExtIndex = (int)rhs.GetConstantOperand(1);
		if (((lExtIndex & 1) == 1) && ((rExtIndex & 1) == 0) && ((hOpcode == X86ISD.HADD) || (hOpcode == X86ISD.FHADD)))
			Swap!(ref lExtIndex, ref rExtIndex);
		if (((lExtIndex & 1) != 0) || (rExtIndex != (lExtIndex + 1)))
			return op;
		var x = lhs[0];
		let vecVT = x.Type;
		int bitWidth = vecVT.Bits;
		int numLanes = bitWidth / 128;
		int numEltsPerLane = vecVT.Count / numLanes;
		// Creating a 256-bit horizontal op would be wasteful, and there is no 512-bit
		// equivalent, so extract the 256/512-bit source op to 128-bit if we can.
		if ((bitWidth == 256) || (bitWidth == 512))
		{
			int laneIdx = lExtIndex / numEltsPerLane;
			x = Extract128BitVector(x, laneIdx * numEltsPerLane, dag, loc);
			lExtIndex %= numEltsPerLane;
		}
		// add (extractelt (X, 0), extractelt (X, 1)) --> extractelt (hadd X, X), 0
		// add (extractelt (X, 1), extractelt (X, 0)) --> extractelt (hadd X, X), 0
		// add (extractelt (X, 2), extractelt (X, 3)) --> extractelt (hadd X, X), 1
		// sub (extractelt (X, 0), extractelt (X, 1)) --> extractelt (hsub X, X), 0
		let hOp = dag.GetNode(hOpcode, loc, x.Type, x, x);
		return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, op.SimpleType, hOp, dag.GetVectorIdxConstant((uint64)(lExtIndex / 2), loc));
	}

	/// Depending on uarch and/or optimizing for size, we might prefer to use a
	/// vector operation in place of the typical scalar operation.
	SDValue LowerFaddFsub(SDValue op, SelectionDAG dag)
	{
		return LowerAddSubToHorizontalOp(op, op, dag, mSubtarget);
	}

	/// ISD::FROUND is defined to round to nearest with ties rounding away from 0.
	/// This mode isn't supported in hardware on X86. But as long as we aren't
	/// compiling with trapping math, we can emulate this with
	/// trunc(X + copysign(nextafter(0.5, 0.0), X)).
	static SDValue LowerFROUND(SDValue op, SelectionDAG dag)
	{
		var n0 = op[0];
		SDLoc loc = op;
		let type = op.SimpleType;
		// N0 += copysign(nextafter(0.5, 0.0), N0)
		let sem = EVT(type).FloatKind;
		bool ignored = false;
		var point5Pred = APFloat(0.5f);
		point5Pred = point5Pred.Convert(sem);
		point5Pred = point5Pred.Next(true);
		let adder = dag.GetNode(ISD.FCOPYSIGN, loc, type, dag.GetConstantFP(point5Pred, loc, type), n0);
		n0 = dag.GetNode(ISD.FADD, loc, type, n0, adder);
		// Truncate the result to remove fraction.
		return dag.GetNode(ISD.FTRUNC, loc, type, n0);
	}

	/// The only differences between FABS and FNEG are the mask and the logic op.
	/// FNEG also has a folding opportunity for FNEG(FABS(x)).
	static SDValue LowerFABSorFNEG(SDValue op, SelectionDAG dag)
	{
		let isFABS = op.Opcode == ISD.FABS;
		// If this is a FABS and it has an FNEG user, bail out to fold the combination
		// into an FNABS. We'll lower the FABS after that if it is still in use.
		if (isFABS)
		{
			for (let user in op.mNode.Users)
			{
				if (user.mOpcode == ISD.FNEG)
					return op;
			}
		}
		SDLoc loc = op;
		let type = op.SimpleType;
		let isF128 = type == MVT.f128;
		// FIXME: Use function attribute "OptimizeForSize" and/or CodeGenOptLevel to
		// decide if we should generate a 16-byte constant mask when we only need 4 or
		// 8 bytes for the scalar case.
		// There are no scalar bitwise logical SSE/AVX instructions, so we
		// generate a 16-byte vector constant and logic op even for the scalar case.
		// Using a 16-byte mask allows folding the load of the mask with
		// the logic op, so it can save (~4 bytes) on code size.
		let isFakeVector = !type.IsVector && !isF128;
		var logicVT = type;
		if (isFakeVector)
			logicVT = (type == MVT.f64) ? MVT.v2f64 : ((type == MVT.f32) ? MVT.v4f32 : MVT.v8f16);
		int eltBits = type.ScalarBits;
		// For FABS, mask is 0x7f...; for FNEG, mask is 0x80...
		let maskElt = isFABS ? APInt.SignedMax(eltBits) : APInt.SignedMin(eltBits);
		let sem = EVT(type).FloatKind;
		let mask = dag.GetConstantFP(APFloat(sem, maskElt), loc, logicVT);
		let op0 = op[0];
		let isFNABS = !isFABS && (op0.Opcode == ISD.FABS);
		int32 logicOp = isFABS ? X86ISD.FAND : (isFNABS ? X86ISD.FOR : X86ISD.FXOR);
		var operand = isFNABS ? op0[0] : op0;
		if (type.IsVector || isF128)
			return dag.GetNode(logicOp, loc, logicVT, operand, mask);
		// For the scalar case extend to a 128-bit vector, perform the logic op,
		// and extract the scalar result back out.
		operand = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, logicVT, operand);
		let logicNode = dag.GetNode(logicOp, loc, logicVT, operand, mask);
		return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, logicNode, dag.GetVectorIdxConstant(0, loc));
	}

	static SDValue LowerFCOPYSIGN(SDValue op, SelectionDAG dag)
	{
		var mag = op[0];
		var sign = op[1];
		SDLoc loc = op;
		// If the sign operand is smaller, extend it first.
		let type = op.SimpleType;
		if (sign.SimpleType.Bits < type.Bits)
			sign = dag.GetNode(ISD.FP_EXTEND, loc, type, sign);
		// And if it is bigger, shrink it first.
		if (sign.SimpleType.Bits > type.Bits)
			sign = dag.GetNode(ISD.FP_ROUND, loc, type, sign, dag.GetIntPtrConstant(0, loc, true));
		// At this point the operands and the result should have the same
		// type, and that won't be f80 since that is not custom lowered.
		let isF128 = type == MVT.f128;
		let sem = EVT(type).FloatKind;
		// Perform all scalar logic operations as 16-byte vectors because there are no
		// scalar FP logic instructions in SSE.
		// TODO: This isn't necessary. If we used scalar types, we might avoid some
		// unnecessary splats, but we might miss load folding opportunities. Should
		// this decision be based on OptimizeForSize?
		let isFakeVector = !type.IsVector && !isF128;
		var logicVT = type;
		if (isFakeVector)
			logicVT = (type == MVT.f64) ? MVT.v2f64 : ((type == MVT.f32) ? MVT.v4f32 : MVT.v8f16);
		// The mask constants are automatically splatted for vector types.
		int eltSizeInBits = type.ScalarBits;
		let signMask = dag.GetConstantFP(APFloat(sem, APInt.SignedMin(eltSizeInBits)), loc, logicVT);
		let magMask = dag.GetConstantFP(APFloat(sem, APInt.SignedMax(eltSizeInBits)), loc, logicVT);
		// First, clear all bits but the sign bit from the second operand (sign).
		if (isFakeVector)
			sign = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, logicVT, sign);
		let signBit = dag.GetNode(X86ISD.FAND, loc, logicVT, sign, signMask);
		// Next, clear the sign bit from the first operand (magnitude).
		// TODO: If we had general constant folding for FP logic ops, this check
		// wouldn't be necessary.
		SDValue magBits = default;
		let op0CN = SDPattern.IsConstOrConstSplatFP(mag);
		if (op0CN != null)
		{
			var apf = op0CN.APFValue;
			apf = apf.Abs();
			magBits = dag.GetConstantFP(apf, loc, logicVT);
		}
		else
		{
			// If the magnitude operand wasn't a constant, we need to AND out the sign.
			if (isFakeVector)
				mag = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, logicVT, mag);
			magBits = dag.GetNode(X86ISD.FAND, loc, logicVT, mag, magMask);
		}
		// OR the magnitude value with the sign bit.
		let or = dag.GetNode(X86ISD.FOR, loc, logicVT, magBits, signBit);
		return !isFakeVector ? or : dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, or, dag.GetVectorIdxConstant(0, loc));
	}

	static SDValue LowerFGETSIGN(SDValue op, SelectionDAG dag)
	{
		let n0 = op[0];
		SDLoc loc = op;
		let type = op.SimpleType;
		let opVT = n0.SimpleType;
		// Lower ISD::FGETSIGN to (AND (X86ISD::MOVMSK ...) 1).
		let vecVT = (opVT == MVT.f32) ? MVT.v4f32 : MVT.v2f64;
		var res = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, vecVT, n0);
		res = dag.GetNode(X86ISD.MOVMSK, loc, MVT.i32, res);
		res = dag.GetZExtOrTrunc(res, loc, type);
		res = dag.GetNode(ISD.AND, loc, type, res, dag.GetConstant(1, loc, type));
		return res;
	}

	static SDValue LowerFLDEXP(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		SDLoc loc = op;
		var x = op[0];
		let xTy = x.SimpleType;
		var exp = op[1];
		switch (xTy)
		{
		case MVT.f16:
			if (!subtarget.HasFP16)
				x = dag.GetFPExtendOrRound(x, loc, MVT.f32);
			fallthrough;
		case MVT.f32, MVT.f64:
			let type = MVT.Vector(x.SimpleType, 128 / x.SimpleType.Bits);
			exp = dag.GetNode(ISD.SINT_TO_FP, loc, x.Type, exp);
			let vx = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, x);
			let vExp = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, exp);
			let scalefs = dag.GetNode(X86ISD.SCALEFS, loc, type, vx, vExp);
			let final = dag.GetExtractVectorElt(loc, x.Type, scalefs, 0);
			return dag.GetFPExtendOrRound(final, loc, xTy);
		case MVT.v4f32, MVT.v2f64, MVT.v8f32, MVT.v4f64, MVT.v16f32, MVT.v8f64:
			if ((xTy.Bits == 512) || subtarget.HasVLX)
			{
				exp = dag.GetNode(ISD.SINT_TO_FP, loc, xTy, exp);
				return dag.GetNode(X86ISD.SCALEF, loc, xTy, x, exp);
			}
		case MVT.v8f16, MVT.v16f16:
			if (subtarget.HasFP16)
			{
				if (subtarget.HasVLX)
				{
					exp = dag.GetNode(ISD.SINT_TO_FP, loc, xTy, exp);
					return dag.GetNode(X86ISD.SCALEF, loc, xTy, x, exp);
				}
				break;
			}
			x = dag.GetFPExtendOrRound(x, loc, MVT.Vector(MVT.f32, xTy.Count));
			exp = dag.GetSExtOrTrunc(exp, loc, x.SimpleType.ChangeTypeToInteger());
		case MVT.v32f16:
			if (subtarget.HasFP16)
			{
				exp = dag.GetNode(ISD.SINT_TO_FP, loc, xTy, exp);
				return dag.GetNode(X86ISD.SCALEF, loc, xTy, x, exp);
			}
			return SplitVectorOp(op, dag, loc);
		default:
			return default;
		}
		let wideX = WidenSubVector(x, true, subtarget, dag, loc, 512);
		let wideExp = WidenSubVector(exp, true, subtarget, dag, loc, 512);
		exp = dag.GetNode(ISD.SINT_TO_FP, loc, wideExp.SimpleType, exp);
		let scalef = dag.GetNode(X86ISD.SCALEF, loc, wideX.Type, wideX, wideExp);
		let final = dag.GetExtractSubvector(loc, x.SimpleType, scalef, 0);
		return dag.GetFPExtendOrRound(final, loc, xTy);
	}
}
