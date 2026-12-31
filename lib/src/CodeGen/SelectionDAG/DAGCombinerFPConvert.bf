// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/DAGCombiner.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Analysis;
using BeefLLVM.Support;
using static BeefLLVM.CodeGen.SDPatternMatch;

namespace BeefLLVM.CodeGen;

extension DAGCombiner
{
	/// copysign(x, fp_extend(y)) -> copysign(x, y)
	/// copysign(x, fp_round(y)) -> copysign(x, y)
	/// Operands to the functions are the type of X and Y respectively.
	bool CanCombineFCOPYSIGNEXTENDROUND(EVT xTy, EVT yTy)
	{
		// Always fold no-op FP casts.
		if (xTy == yTy)
			return true;
		// Do not optimize out type conversion of f128 type yet.
		// For some targets like x86_64, configuration is changed to keep one f128
		// value in one SSE register, but instruction selection cannot handle
		// FCOPYSIGN on SSE registers yet.
		if (yTy == MVT.f128)
			return false;
		// Avoid mismatched vector operand types, for better instruction selection.
		return !yTy.IsVector;
	}

	bool CanCombineFCOPYSIGNEXTENDROUND(SDNode n)
	{
		let n1 = n[1];
		if ((n1.Opcode != ISD.FP_EXTEND) && (n1.Opcode != ISD.FP_ROUND))
			return false;
		let n1vt = n1.mNode.GetType(0);
		let n1Op0VT = n1.mNode[0].Type;
		return CanCombineFCOPYSIGNEXTENDROUND(n1vt, n1Op0VT);
	}

	SDValue VisitFCOPYSIGN(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let type = n.GetType(0);
		SDLoc loc = n;
		// fold (fcopysign c1, c2) -> fcopysign(c1,c2)
		let c = mDAG.FoldConstantArithmetic(ISD.FCOPYSIGN, loc, type, SDValue[?](n0, n1));
		if (c.IsValid)
			return c;
		// copysign(x, fp_extend(y)) -> copysign(x, y)
		// copysign(x, fp_round(y)) -> copysign(x, y)
		if (CanCombineFCOPYSIGNEXTENDROUND(n))
			return mDAG.GetNode(ISD.FCOPYSIGN, loc, type, n0, n1[0]);
		if (SimplifyDemandedBits(SDValue(n, 0)))
			return SDValue(n, 0);
		if (type != n1.Type)
			return default;
		// If this is equivalent to a disjoint or, replace it with one. This can
		// happen if the sign operand is a sign mask (i.e., x << sign_bit_position).
		if (mDAG.SignBitIsZeroFP(n0) && mDAG.ComputeKnownBits(n1).mZero.IsSignedMax)
		{
			// TODO: Just directly match the shift pattern. computeKnownBits is heavy
			// for a such a narrowly targeted case.
			let intVT = type.ChangeTypeToInteger();
			// TODO: It appears to be profitable in some situations to unconditionally
			// emit a fabs(n0) to perform this combine.
			let castSrc0 = mDAG.GetNode(ISD.BITCAST, loc, intVT, n0);
			let castSrc1 = mDAG.GetNode(ISD.BITCAST, loc, intVT, n1);
			let signOr = mDAG.GetNode(ISD.OR, loc, intVT, castSrc0, castSrc1, SDNodeFlags.Disjoint);
			return mDAG.GetNode(ISD.BITCAST, loc, type, signOr);
		}
		return default;
	}

	SDValue VisitFPOW(SDNode n)
	{
		let exponentC = SDPattern.IsConstOrConstSplatFP(n[1]);
		if (exponentC == null)
			return default;
		let flagsInserter = scope SDFlagInserter(mDAG, n);
		// Try to convert x ** (1/3) into cube root.
		// TODO: Handle the various flavors of long double.
		// TODO: Since we're approximating, we don't need an exact 1/3 exponent.
		//       Some range near 1/3 should be fine.
		let type = n.GetType(0);
		if (((type == MVT.f32) && exponentC.APFValue.IsExactlyValue(1.0f / 3.0f)) || ((type == MVT.f64) && exponentC.APFValue.IsExactlyValue(1.0 / 3.0)))
		{
			// pow(-0.0, 1/3) = +0.0; cbrt(-0.0) = -0.0.
			// pow(-inf, 1/3) = +inf; cbrt(-inf) = -inf.
			// pow(-val, 1/3) =  nan; cbrt(-val) = -num.
			// For regular numbers, rounding may cause the results to differ.
			// Therefore, we require { nsz ninf nnan afn } for this transform.
			// TODO: We could select out the special cases if we don't have nsz/ninf.
			let flags = n.mFlags;
			if (!flags.Has(.NoSignedZeros) || !flags.Has(.NoInfs) || !flags.Has(.NoNaNs) || !flags.Has(.ApproximateFuncs))
				return default;
			// Do not create a cbrt() libcall if the target does not have it, and do not
			// turn a pow that has lowering support into a cbrt() libcall.
			if (!mDAG.mLibInfo.Has(.Cbrt) || (!mDAG.mTLI.IsOperationExpand(ISD.FPOW, type) && mDAG.mTLI.IsOperationExpand(ISD.FCBRT, type)))
				return default;
			return mDAG.GetNode(ISD.FCBRT, n, type, n[0]);
		}
		// Try to convert x ** (1/4) and x ** (3/4) into square roots.
		// x ** (1/2) is canonicalized to sqrt, so we do not bother with that case.
		// TODO: This could be extended (using a target hook) to handle smaller
		// power-of-2 fractional exponents.
		let exponentIs025 = exponentC.APFValue.IsExactlyValue(0.25);
		let exponentIs075 = exponentC.APFValue.IsExactlyValue(0.75);
		if (exponentIs025 || exponentIs075)
		{
			// pow(-0.0, 0.25) = +0.0; sqrt(sqrt(-0.0)) = -0.0.
			// pow(-inf, 0.25) = +inf; sqrt(sqrt(-inf)) =  NaN.
			// pow(-0.0, 0.75) = +0.0; sqrt(-0.0) * sqrt(sqrt(-0.0)) = +0.0.
			// pow(-inf, 0.75) = +inf; sqrt(-inf) * sqrt(sqrt(-inf)) =  NaN.
			// For regular numbers, rounding may cause the results to differ.
			// Therefore, we require { nsz ninf afn } for this transform.
			// TODO: We could select out the special cases if we don't have nsz/ninf.
			let flags = n.mFlags;
			// We only need no signed zeros for the 0.25 case.
			if ((!flags.Has(.NoSignedZeros) && exponentIs025) || !flags.Has(.NoInfs) || !flags.Has(.ApproximateFuncs))
				return default;
			// Don't double the number of libcalls. We are trying to inline fast code.
			if (!mDAG.mTLI.IsOperationLegalOrCustom(ISD.FSQRT, type))
				return default;
			// Assume that libcalls are the smallest code.
			// TODO: This restriction should probably be lifted for vectors.
			if (mForCodeSize)
				return default;
			// pow(X, 0.25) --> sqrt(sqrt(X))
			SDLoc loc = n;
			let sqrt = mDAG.GetNode(ISD.FSQRT, loc, type, n[0]);
			let sqrtSqrt = mDAG.GetNode(ISD.FSQRT, loc, type, sqrt);
			if (exponentIs025)
				return sqrtSqrt;
			// pow(X, 0.75) --> sqrt(X) * sqrt(sqrt(X))
			return mDAG.GetNode(ISD.FMUL, loc, type, sqrt, sqrtSqrt);
		}
		return default;
	}

	SDValue FoldFPToIntToFP(SDNode n, SDLoc loc, SelectionDAG dag, TargetLowering tli)
	{
		// We can fold the fpto[us]i -> [us]itofp pattern into a single ftrunc.
		// Additionally, if there are clamps ([us]min or [us]max) around
		// the fpto[us]i, we can fold those into fminnum/fmaxnum around the ftrunc.
		// If NoSignedZerosFPMath is enabled, this is a direct replacement.
		// Otherwise, for strict math, we must handle edge cases:
		// 1. For unsigned conversions, use FABS to handle negative cases. Take -0.0
		// as example, it first becomes integer 0, and is converted back to +0.0.
		// FTRUNC on its own could produce -0.0.
		// FIXME: We should be able to use node-level FMF here.
		let type = n.GetType(0);
		if (!tli.IsOperationLegal(ISD.FTRUNC, type))
			return default;
		let isUnsigned = n.mOpcode == ISD.UINT_TO_FP;
		let isSigned = n.mOpcode == ISD.SINT_TO_FP;
		let isSignedZeroSafe = dag.mTLI.mTM.mOptions.mNoSignedZerosFPMath || dag.CanIgnoreSignBitOfZero(SDValue(n, 0));
		// For signed conversions: The optimization changes signed zero behavior.
		if (isSigned && !isSignedZeroSafe)
			return default;
		// For unsigned conversions, we need FABS to canonicalize -0.0 to +0.0
		// (unless outputting a signed zero is OK).
		if (isUnsigned && !isSignedZeroSafe && !tli.IsFAbsFree(type))
			return default;
		// Collect potential clamp operations (outermost to innermost) and peel.
		int maxClamps = 2;
		let clamps = scope List<(bool isMin, SDValue constant)>();
		int32 minOp = isUnsigned ? ISD.UMIN : ISD.SMIN;
		int32 maxOp = isUnsigned ? ISD.UMAX : ISD.SMAX;
		var intVal = n[0];
		for (int level = 0; level < maxClamps; level++)
		{
			if (!intVal.HasOneUse || ((intVal.Opcode != minOp) && (intVal.Opcode != maxOp)))
				break;
			var rhs = intVal[1];
			APInt intConst = default;
			if (let intConstNode = rhs.mNode as ConstantSDNode)
				intConst = intConstNode.APIntValue;
			else if (!SDPattern.IsConstantSplatVector(rhs.mNode, out intConst))
				return default;
			let fpConst = APFloat.FromInt(type.FloatKind, intConst, isSigned);
			// Verify roundtrip exactness.
			let roundTrip = fpConst.ConvertToInteger(intConst.Width, isUnsigned, .TowardZero, let isExact);
			if (!isExact || (roundTrip != intConst))
				return default;
			let isMin = intVal.Opcode == minOp;
			clamps.Add((isMin, dag.GetConstantFP(fpConst, loc, type)));
			intVal = intVal[0];
		}
		// Check that the sequence ends with the correct kind of fpto[us]i.
		int32 fpToIntOp = isUnsigned ? ISD.FP_TO_UINT : ISD.FP_TO_SINT;
		if ((intVal.Opcode != fpToIntOp) || (intVal[0].Type != type))
			return default;
		var result = intVal[0];
		if (isUnsigned && !isSignedZeroSafe && tli.IsFAbsFree(type))
			result = dag.GetNode(ISD.FABS, loc, type, result);
		result = dag.GetNode(ISD.FTRUNC, loc, type, result);
		// Apply clamps, if any, in reverse order (innermost first).
		for (let clamp in clamps.Reversed)
		{
			let fpClampOp = GetMinMaxOpcodeForClamp(clamp.isMin, result, clamp.constant, dag, tli);
			if (fpClampOp == ISD.DELETED_NODE)
				return default;
			result = dag.GetNode((int32)fpClampOp, loc, type, result, clamp.constant);
		}
		return result;
	}

	SDValue VisitSINTTOFP(SDNode n)
	{
		let n0 = n[0];
		let type = n.GetType(0);
		let opVT = n0.Type;
		SDLoc loc = n;
		// [us]itofp(undef) = 0, because the result value is bounded.
		if (n0.IsUndef)
			return mDAG.GetConstantFP(0.0, loc, type);
		// fold (sint_to_fp c1) -> c1fp
		// ...but only if the target supports immediate floating-point values
		if (!mLegalOperations || mTLI.IsOperationLegalOrCustom(ISD.ConstantFP, type))
		{
			let c = mDAG.FoldConstantArithmetic(ISD.SINT_TO_FP, loc, type, SDValue[?](n0));
			if (c.IsValid)
				return c;
		}
		// If the input is a legal type, and SINT_TO_FP is not legal on this target,
		// but UINT_TO_FP is legal on this target, try to convert.
		if (!HasOperation(ISD.SINT_TO_FP, opVT) && HasOperation(ISD.UINT_TO_FP, opVT))
		{
			// If the sign bit is known to be zero, we can change this to UINT_TO_FP.
			if (mDAG.SignBitIsZero(n0))
				return mDAG.GetNode(ISD.UINT_TO_FP, loc, type, n0);
		}
		// The next optimizations are desirable only if SELECT_CC can be lowered.
		// fold (sint_to_fp (setcc x, y, cc)) -> (select (setcc x, y, cc), -1.0, 0.0)
		if ((n0.Opcode == ISD.SETCC) && (n0.Type == MVT.i1) && !type.IsVector && (!mLegalOperations || mTLI.IsOperationLegalOrCustom(ISD.ConstantFP, type)))
			return mDAG.GetSelect(loc, type, n0, mDAG.GetConstantFP(-1.0, loc, type), mDAG.GetConstantFP(0.0, loc, type));
		// fold (sint_to_fp (zext (setcc x, y, cc))) ->
		//      (select (setcc x, y, cc), 1.0, 0.0)
		if ((n0.Opcode == ISD.ZERO_EXTEND) && (n0[0].Opcode == ISD.SETCC) && !type.IsVector &&
			(!mLegalOperations || mTLI.IsOperationLegalOrCustom(ISD.ConstantFP, type)))
			return mDAG.GetSelect(loc, type, n0[0], mDAG.GetConstantFP(1.0, loc, type), mDAG.GetConstantFP(0.0, loc, type));
		let fTrunc = FoldFPToIntToFP(n, loc, mDAG, mTLI);
		if (fTrunc.IsValid)
			return fTrunc;
		// fold (sint_to_fp (trunc nsw x)) -> (sint_to_fp x)
		if ((n0.Opcode == ISD.TRUNCATE) && n0.mNode.mFlags.Has(.NoSignedWrap) && mTLI.IsTypeDesirableForOp(ISD.SINT_TO_FP, n0[0].Type))
			return mDAG.GetNode(ISD.SINT_TO_FP, loc, type, n0[0]);
		return default;
	}

	SDValue VisitUINTTOFP(SDNode n)
	{
		let n0 = n[0];
		let type = n.GetType(0);
		let opVT = n0.Type;
		SDLoc loc = n;
		// [us]itofp(undef) = 0, because the result value is bounded.
		if (n0.IsUndef)
			return mDAG.GetConstantFP(0.0, loc, type);
		// fold (uint_to_fp c1) -> c1fp
		// ...but only if the target supports immediate floating-point values
		if (!mLegalOperations || mTLI.IsOperationLegalOrCustom(ISD.ConstantFP, type))
		{
			let c = mDAG.FoldConstantArithmetic(ISD.UINT_TO_FP, loc, type, SDValue[?](n0));
			if (c.IsValid)
				return c;
		}
		// If the input is a legal type, and UINT_TO_FP is not legal on this target,
		// but SINT_TO_FP is legal on this target, try to convert.
		if (!HasOperation(ISD.UINT_TO_FP, opVT) && HasOperation(ISD.SINT_TO_FP, opVT))
		{
			// If the sign bit is known to be zero, we can change this to SINT_TO_FP.
			if (mDAG.SignBitIsZero(n0))
				return mDAG.GetNode(ISD.SINT_TO_FP, loc, type, n0);
		}
		// fold (uint_to_fp (setcc x, y, cc)) -> (select (setcc x, y, cc), 1.0, 0.0)
		if ((n0.Opcode == ISD.SETCC) && !type.IsVector && (!mLegalOperations || mTLI.IsOperationLegalOrCustom(ISD.ConstantFP, type)))
			return mDAG.GetSelect(loc, type, n0, mDAG.GetConstantFP(1.0, loc, type), mDAG.GetConstantFP(0.0, loc, type));
		let fTrunc = FoldFPToIntToFP(n, loc, mDAG, mTLI);
		if (fTrunc.IsValid)
			return fTrunc;
		// fold (uint_to_fp (trunc nuw x)) -> (uint_to_fp x)
		if ((n0.Opcode == ISD.TRUNCATE) && n0.mNode.mFlags.Has(.NoUnsignedWrap) && mTLI.IsTypeDesirableForOp(ISD.UINT_TO_FP, n0[0].Type))
			return mDAG.GetNode(ISD.UINT_TO_FP, loc, type, n0[0]);
		return default;
	}

	/// Fold (fp_to_{s/u}int ({s/u}int_to_fpx)) -> zext x, sext x, trunc x, or x
	SDValue FoldIntToFPToInt(SDNode n, SDLoc loc, SelectionDAG dag)
	{
		let n0 = n[0];
		let type = n.GetType(0);
		if ((n0.Opcode != ISD.UINT_TO_FP) && (n0.Opcode != ISD.SINT_TO_FP))
			return default;
		let src = n0[0];
		let srcVT = src.Type;
		let isInputSigned = n0.Opcode == ISD.SINT_TO_FP;
		let isOutputSigned = n.mOpcode == ISD.FP_TO_SINT;
		// We can safely assume the conversion won't overflow the output range,
		// because (for example) (uint8_t)18293.f is undefined behavior.
		// Since we can assume the conversion won't overflow, our decision as to
		// whether the input will fit in the float should depend on the minimum
		// of the input range and output range.
		// This means this is also safe for a signed input and unsigned output, since
		// a negative input would lead to undefined behavior.
		int inputSize = srcVT.ScalarBits - (isInputSigned ? 1 : 0);
		int outputSize = type.ScalarBits;
		let actualSize = Math.Min(inputSize, outputSize);
		let sem = n0.Type.FloatKind;
		// We can only fold away the float conversion if the input range can be
		// represented exactly in the float range.
		if (sem.Precision >= actualSize)
		{
			if (type.ScalarBits > srcVT.ScalarBits)
			{
				int32 extOp = (isInputSigned && isOutputSigned) ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND;
				return dag.GetNode(extOp, loc, type, src);
			}
			if (type.ScalarBits < srcVT.ScalarBits)
				return dag.GetNode(ISD.TRUNCATE, loc, type, src);
			return dag.GetBitcast(type, src);
		}
		return default;
	}

	SDValue VisitFPTOSINT(SDNode n)
	{
		let n0 = n[0];
		let type = n.GetType(0);
		SDLoc loc = n;
		// fold (fp_to_sint undef) -> undef
		if (n0.IsUndef)
			return mDAG.GetUndef(type);
		// fold (fp_to_sint c1fp) -> c1
		let c = mDAG.FoldConstantArithmetic(ISD.FP_TO_SINT, loc, type, SDValue[?](n0));
		if (c.IsValid)
			return c;
		return FoldIntToFPToInt(n, loc, mDAG);
	}

	SDValue VisitFPTOUINT(SDNode n)
	{
		let n0 = n[0];
		let type = n.GetType(0);
		SDLoc loc = n;
		// fold (fp_to_uint undef) -> undef
		if (n0.IsUndef)
			return mDAG.GetUndef(type);
		// fold (fp_to_uint c1fp) -> c1
		let c = mDAG.FoldConstantArithmetic(ISD.FP_TO_UINT, loc, type, SDValue[?](n0));
		if (c.IsValid)
			return c;
		return FoldIntToFPToInt(n, loc, mDAG);
	}

	SDValue VisitXROUND(SDNode n)
	{
		let n0 = n[0];
		let type = n.GetType(0);
		// fold (lrint|llrint undef) -> undef
		// fold (lround|llround undef) -> undef
		if (n0.IsUndef)
			return mDAG.GetUndef(type);
		// fold (lrint|llrint c1fp) -> c1
		// fold (lround|llround c1fp) -> c1
		let c = mDAG.FoldConstantArithmetic(n.mOpcode, n, type, SDValue[?](n0));
		if (c.IsValid)
			return c;
		return default;
	}

	SDValue VisitFPROUND(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let type = n.GetType(0);
		SDLoc loc = n;
		// fold (fp_round c1fp) -> c1fp
		let c = mDAG.FoldConstantArithmetic(ISD.FP_ROUND, loc, type, SDValue[?](n0, n1));
		if (c.IsValid)
			return c;
		// fold (fp_round (fp_extend x)) -> x
		if ((n0.Opcode == ISD.FP_EXTEND) && (type == n0[0].Type))
			return n0[0];
		// fold (fp_round (fp_round x)) -> (fp_round x)
		if (n0.Opcode == ISD.FP_ROUND)
		{
			let nIsTrunc = n.GetConstantOperand(1) == 1;
			let n0IsTrunc = n0.GetConstantOperand(1) == 1;
			// Avoid folding legal fp_rounds into non-legal ones.
			if (!HasOperation(ISD.FP_ROUND, type))
				return default;
			// Skip this folding if it results in an fp_round from f80 to f16.
			// f80 to f16 always generates an expensive (and as yet, unimplemented)
			// libcall to __truncxfhf2 instead of selecting native f16 conversion
			// instructions from f32 or f64.  Moreover, the first (value-preserving)
			// fp_round from f80 to either f32 or f64 may become a NOP in platforms like
			// x86.
			if ((n0[0].Type == MVT.f80) && (type == MVT.f16))
				return default;
			// If the first fp_round isn't a value preserving truncation, it might
			// introduce a tie in the second fp_round, that wouldn't occur in the
			// single-step fp_round we want to fold to.
			// In other words, double rounding isn't the same as rounding.
			// Also, this is a value preserving truncation iff both fp_round's are.
			if ((n.mFlags.Has(.AllowContract) && n0.mNode.mFlags.Has(.AllowContract)) || n0IsTrunc)
				return mDAG.GetNode(ISD.FP_ROUND, loc, type, n0[0], mDAG.GetIntPtrConstant((nIsTrunc && n0IsTrunc) ? 1 : 0, loc, true));
		}
		// fold (fp_round (copysign X, Y)) -> (copysign (fp_round X), Y)
		// Note: From a legality perspective, this is a two step transform.  First,
		// we duplicate the fp_round to the arguments of the copysign, then we
		// eliminate the fp_round on Y.  The second step requires an additional
		// predicate to match the implementation above.
		if ((n0.Opcode == ISD.FCOPYSIGN) && n0.mNode.HasOneUse && CanCombineFCOPYSIGNEXTENDROUND(type, n0.Type))
		{
			let tmp = mDAG.GetNode(ISD.FP_ROUND, n0, type, n0[0], n1);
			AddToWorklist(tmp.mNode);
			return mDAG.GetNode(ISD.FCOPYSIGN, loc, type, tmp, n0[1]);
		}
		let newVSel = MatchVSelectOpSizesWithSetCC(n);
		if (newVSel.IsValid)
			return newVSel;
		return default;
	}

	/// Eliminate a floating-point widening of a narrowed value if the fast math
	/// flags allow it.
	SDValue EliminateFPCastPair(SDNode n)
	{
		let n0 = n[0];
		let type = n.GetType(0);
		int32 narrowingOp = 0;
		switch (n.mOpcode)
		{
		case ISD.FP16_TO_FP:
			narrowingOp = ISD.FP_TO_FP16;
		case ISD.BF16_TO_FP:
			narrowingOp = ISD.FP_TO_BF16;
		case ISD.FP_EXTEND:
			narrowingOp = ISD.FP_ROUND;
		default:
			Runtime.FatalError("Expected widening FP cast");
		}
		if ((n0.Opcode == narrowingOp) && (n0[0].Type == type))
		{
			let narrowFlags = n0.mNode.mFlags;
			let widenFlags = n.mFlags;
			// Narrowing can introduce inf and change the encoding of a nan, so the
			// widen must have the nnan and ninf flags to indicate that we don't need to
			// care about that. We are also removing a rounding step, and that requires
			// both the narrow and widen to allow contraction.
			if (widenFlags.Has(.NoNaNs) && widenFlags.Has(.NoInfs) && narrowFlags.Has(.AllowContract) && widenFlags.Has(.AllowContract))
				return n0[0];
		}
		return default;
	}

	SDValue VisitFPEXTEND(SDNode n)
	{
		let flagsInserter = scope SDFlagInserter(mDAG, n);
		var n0 = n[0];
		let type = n.GetType(0);
		SDLoc loc = n;
		if (type.IsVector)
		{
			let foldedVOp = SimplifyVCastOp(n, loc);
			if (foldedVOp.IsValid)
				return foldedVOp;
		}
		// If this is fp_round(fpextend), don't fold it, allow ourselves to be folded.
		if (n.HasOneUse && (n.FirstUser.mOpcode == ISD.FP_ROUND))
			return default;
		// fold (fp_extend c1fp) -> c1fp
		let c = mDAG.FoldConstantArithmetic(ISD.FP_EXTEND, loc, type, SDValue[?](n0));
		if (c.IsValid)
			return c;
		// fold (fp_extend (fp16_to_fp op)) -> (fp16_to_fp op)
		if ((n0.Opcode == ISD.FP16_TO_FP) && (mTLI.GetOperationAction(ISD.FP16_TO_FP, type) == .Legal))
			return mDAG.GetNode(ISD.FP16_TO_FP, loc, type, n0[0]);
		// Turn fp_extend(fp_round(X, 1)) -> x since the fp_round doesn't affect the
		// value of X.
		if ((n0.Opcode == ISD.FP_ROUND) && (n0.GetConstantOperand(1) == 1))
		{
			let inValue = n0[0];
			if (inValue.Type == type)
				return inValue;
			if (type.BitsLT(inValue.Type))
				return mDAG.GetNode(ISD.FP_ROUND, loc, type, inValue, n0[1]);
			return mDAG.GetNode(ISD.FP_EXTEND, loc, type, inValue);
		}
		// fold (fpext (load x)) -> (fpext (fptrunc (extload x)))
		if (SDPattern.IsNormalLoad(n0.mNode) && n0.HasOneUse && mTLI.IsLoadExtLegalOrCustom(LoadExtType.ExtLoad, type, n0.Type))
		{
			let ln0 = (LoadSDNode)n0.mNode;
			let extLoad = mDAG.GetExtLoad(LoadExtType.ExtLoad, loc, type, ln0.Chain, ln0.BasePtr, n0.Type, ln0.mMMO);
			CombineTo(n, extLoad);
			CombineTo(n0.mNode, mDAG.GetNode(ISD.FP_ROUND, n0, n0.Type, extLoad, mDAG.GetIntPtrConstant(1, n0, true)), extLoad.GetValue(1));
			return SDValue(n, 0);
			// Return N so it doesn't get rechecked!
		}
		let newVSel = MatchVSelectOpSizesWithSetCC(n);
		if (newVSel.IsValid)
			return newVSel;
		let castEliminated = EliminateFPCastPair(n);
		if (castEliminated.IsValid)
			return castEliminated;
		return default;
	}

	SDValue VisitFCEIL(SDNode n)
	{
		let n0 = n[0];
		let type = n.GetType(0);
		// fold (fceil c1) -> fceil(c1)
		let c = mDAG.FoldConstantArithmetic(ISD.FCEIL, n, type, SDValue[?](n0));
		if (c.IsValid)
			return c;
		return default;
	}

	SDValue VisitFTRUNC(SDNode n)
	{
		let n0 = n[0];
		let type = n.GetType(0);
		// fold (ftrunc c1) -> ftrunc(c1)
		let c = mDAG.FoldConstantArithmetic(ISD.FTRUNC, n, type, SDValue[?](n0));
		if (c.IsValid)
			return c;
		// fold ftrunc (known rounded int x) -> x
		// ftrunc is a part of fptosi/fptoui expansion on some targets, so this is
		// likely to be generated to extract integer from a rounded floating value.
		switch (n0.Opcode)
		{
		case ISD.FRINT, ISD.FTRUNC, ISD.FNEARBYINT, ISD.FROUNDEVEN, ISD.FFLOOR, ISD.FCEIL:
			return n0;
		default:
			break;
		}
		return default;
	}

	SDValue VisitFFREXP(SDNode n)
	{
		let n0 = n[0];
		// fold (ffrexp c1) -> ffrexp(c1)
		if (mDAG.IsConstantFPBuildVectorOrConstantFP(n0))
			return mDAG.GetNode(ISD.FFREXP, n, n.mTypes, n0);
		return default;
	}

	SDValue VisitFFLOOR(SDNode n)
	{
		let n0 = n[0];
		let type = n.GetType(0);
		// fold (ffloor c1) -> ffloor(c1)
		let c = mDAG.FoldConstantArithmetic(ISD.FFLOOR, n, type, SDValue[?](n0));
		if (c.IsValid)
			return c;
		return default;
	}

	SDValue VisitFNEG(SDNode n)
	{
		let n0 = n[0];
		let type = n.GetType(0);
		let flagsInserter = scope SDFlagInserter(mDAG, n);
		// Constant fold FNEG.
		let c = mDAG.FoldConstantArithmetic(ISD.FNEG, n, type, SDValue[?](n0));
		if (c.IsValid)
			return c;
		let negN0 = mTLI.GetNegatedExpression(n0, mDAG, mLegalOperations, mForCodeSize);
		if (negN0.IsValid)
			return negN0;
		// -(X-Y) -> (Y-X) is unsafe because when X==Y, -0.0 != +0.0
		// FIXME: This is duplicated in getNegatibleCost, but getNegatibleCost doesn't
		// know it was called from a context with a nsz flag if the input fsub does
		// not.
		if ((n0.Opcode == ISD.FSUB) && n.mFlags.Has(.NoSignedZeros) && n0.HasOneUse)
			return mDAG.GetNode(ISD.FSUB, n, type, n0[1], n0[0]);
		if (SimplifyDemandedBits(SDValue(n, 0)))
			return SDValue(n, 0);
		let cast = FoldSignChangeInBitcast(n);
		if (cast.IsValid)
			return cast;
		return default;
	}

	SDValue VisitFMinMax(SDNode n)
	{
		let n0 = n[0];
		let n1 = n[1];
		let type = n.GetType(0);
		let flags = n.mFlags;
		int32 opc = n.mOpcode;
		let propAllNaNsToQNaNs = (opc == ISD.FMINIMUM) || (opc == ISD.FMAXIMUM);
		let returnsOtherForAllNaNs = (opc == ISD.FMINIMUMNUM) || (opc == ISD.FMAXIMUMNUM);
		let isMin = (opc == ISD.FMINNUM) || (opc == ISD.FMINIMUM) || (opc == ISD.FMINIMUMNUM);
		let flagsInserter = scope SDFlagInserter(mDAG, n);
		// Constant fold.
		let c = mDAG.FoldConstantArithmetic(opc, n, type, SDValue[?](n0, n1));
		if (c.IsValid)
			return c;
		// Canonicalize to constant on RHS.
		if (mDAG.IsConstantFPBuildVectorOrConstantFP(n0) && !mDAG.IsConstantFPBuildVectorOrConstantFP(n1))
			return mDAG.GetNode(n.mOpcode, n, type, n1, n0);
		let n1cfp = SDPattern.IsConstOrConstSplatFP(n1);
		if (n1cfp != null)
		{
			let af = n1cfp.APFValue;
			// minnum(X, qnan) -> X
			// maxnum(X, qnan) -> X
			// minimum(X, nan) -> qnan
			// maximum(X, nan) -> qnan
			// minimumnum(X, nan) -> X
			// maximumnum(X, nan) -> X
			if (af.IsNaN)
			{
				if (propAllNaNsToQNaNs)
				{
					if (af.IsSignaling)
						return mDAG.GetConstantFP(af.MakeQuiet(), n, type);
					return n[1];
				}
				else if (returnsOtherForAllNaNs || !af.IsSignaling)
					return n[0];
				return default;
			}
			// In the following folds, inf can be replaced with the largest finite
			// float, if the ninf flag is set.
			if (af.IsInfinity || (flags.Has(.NoInfs) && af.IsLargest))
			{
				// minimum(X, -inf) -> -inf if nnan
				// maximum(X, +inf) -> +inf if nnan
				// minimumnum(X, -inf) -> -inf
				// maximumnum(X, +inf) -> +inf
				if ((isMin == af.IsNegative) && (returnsOtherForAllNaNs || flags.Has(.NoNaNs)))
					return n[1];
				// minnum(X, +inf) -> X if nnan
				// maxnum(X, -inf) -> X if nnan
				// minimum(X, +inf) -> X (ignoring quieting of sNaNs)
				// maximum(X, -inf) -> X (ignoring quieting of sNaNs)
				// minimumnum(X, +inf) -> X if nnan
				// maximumnum(X, -inf) -> X if nnan
				if ((isMin != af.IsNegative) && (propAllNaNsToQNaNs || flags.Has(.NoNaNs)))
					return n[0];
			}
		}
		// There are no VECREDUCE variants of FMINIMUMNUM or FMAXIMUMNUM
		if ((opc == ISD.FMINIMUMNUM) || (opc == ISD.FMAXIMUMNUM))
			return default;
		let sd = ReassociateReduction(propAllNaNsToQNaNs ? (isMin ? ISD.VECREDUCE_FMINIMUM : ISD.VECREDUCE_FMAXIMUM) : (isMin ?
			ISD.VECREDUCE_FMIN : ISD.VECREDUCE_FMAX), opc, n, type, n0, n1, flags);
		if (sd.IsValid)
			return sd;
		return default;
	}

	SDValue VisitFABS(SDNode n)
	{
		let n0 = n[0];
		let type = n.GetType(0);
		SDLoc loc = n;
		// fold (fabs c1) -> fabs(c1)
		let c = mDAG.FoldConstantArithmetic(ISD.FABS, loc, type, SDValue[?](n0));
		if (c.IsValid)
			return c;
		if (SimplifyDemandedBits(SDValue(n, 0)))
			return SDValue(n, 0);
		let cast = FoldSignChangeInBitcast(n);
		if (cast.IsValid)
			return cast;
		return default;
	}
}
