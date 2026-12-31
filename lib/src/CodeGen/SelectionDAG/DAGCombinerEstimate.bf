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
	/// Given an ISD::SDIV node expressing a divide by constant, return
	/// a DAG expression to select that will generate the same value by multiplying
	/// by a magic number.
	/// Ref: "Hacker's Delight" or "The PowerPC Compiler Writer's Guide".
	SDValue BuildSDIV(SDNode n)
	{
		// when optimising for minimum size, we don't want to expand a div to a mul
		// and a shift.
		if (mDAG.mMF.mSource.HasMinSize)
			return default;
		let built = scope List<SDNode>();
		let s = mTLI.BuildSDIV(n, mDAG, mLegalOperations, mLegalTypes, built);
		if (s.IsValid)
		{
			for (let n in built)
				AddToWorklist(n);
			return s;
		}
		return default;
	}

	/// Given an ISD::SDIV node expressing a divide by constant power of 2, return a
	/// DAG expression that will generate the same value by right shifting.
	SDValue BuildSDIVPow2(SDNode n)
	{
		let c = SDPattern.IsConstOrConstSplat(n[1]);
		if (c == null)
			return default;
		// Avoid division by zero.
		if (c.IsZero)
			return default;
		let built = scope List<SDNode>();
		let s = mTLI.BuildSDIVPow2(n, c.APIntValue, mDAG, built);
		if (s.IsValid)
		{
			for (let n in built)
				AddToWorklist(n);
			return s;
		}
		return default;
	}

	/// Given an ISD::UDIV node expressing a divide by constant, return a DAG
	/// expression that will generate the same value by multiplying by a magic
	/// number.
	/// Ref: "Hacker's Delight" or "The PowerPC Compiler Writer's Guide".
	SDValue BuildUDIV(SDNode n)
	{
		// when optimising for minimum size, we don't want to expand a div to a mul
		// and a shift.
		if (mDAG.mMF.mSource.HasMinSize)
			return default;
		let built = scope List<SDNode>();
		let s = mTLI.BuildUDIV(n, mDAG, mLegalOperations, mLegalTypes, built);
		if (s.IsValid)
		{
			for (let n in built)
				AddToWorklist(n);
			return s;
		}
		return default;
	}

	/// Given an ISD::SREM node expressing a remainder by constant power of 2,
	/// return a DAG expression that will generate the same value.
	SDValue BuildSREMPow2(SDNode n)
	{
		let c = SDPattern.IsConstOrConstSplat(n[1]);
		if (c == null)
			return default;
		// Avoid division by zero.
		if (c.IsZero)
			return default;
		let built = scope List<SDNode>();
		let s = mTLI.BuildSREMPow2(n, c.APIntValue, mDAG, built);
		if (s.IsValid)
		{
			for (let n in built)
				AddToWorklist(n);
			return s;
		}
		return default;
	}

	/// This is basically just a port of takeLog2 from InstCombineMulDivRem.cpp
	/// Returns the node that represents `Log2(Op)`. This may create a new node. If
	/// we are unable to compute `Log2(Op)` its return `SDValue()`.
	/// All nodes will be created at `DL` and the output will be of type `VT`.
	/// This will only return `Log2(Op)` if we can prove `Op` is non-zero. Set
	/// `AssumeNonZero` if this function should simply assume (not require proving
	/// `Op` is non-zero).
	SDValue TakeInexpensiveLog2(SelectionDAG dag, SDLoc loc, EVT type, SDValue op, int depth, bool assumeNonZero)
	{
		var op;
		SDValue PeekThroughCastsAndTrunc(SDValue v)
		{
			var v;
			while (true)
			{
				switch (v.Opcode)
				{
				case ISD.TRUNCATE, ISD.ZERO_EXTEND:
					v = v[0];
				default:
					return v;
				}
			}
		}
		if (type.IsScalableVector)
			return default;
		op = PeekThroughCastsAndTrunc(op);
		// Helper for determining whether a value is a power-2 constant scalar or a
		// vector of such elements.
		let pow2Constants = scope List<APInt>();
		bool IsPowerOfTwo(ConstantSDNode c)
		{
			if (c.IsZero || c.IsOpaque)
				return false;
			// TODO: We may also be able to support negative powers of 2 here.
			if (c.APIntValue.IsPowerOf2)
			{
				pow2Constants.Add(c.APIntValue);
				return true;
			}
			return false;
		}
		if (SDPattern.MatchUnaryPredicate(op, scope => IsPowerOfTwo, false, true))
		{
			if (!type.IsVector)
				return dag.GetConstant((uint64)pow2Constants.Back.LogBase2, loc, type);
			// We need to create a build vector
			if (op.Opcode == ISD.SPLAT_VECTOR)
				return dag.GetSplat(type, loc, dag.GetConstant((uint64)pow2Constants.Back.LogBase2, loc, type.Scalar));
			let log2Ops = scope List<SDValue>();
			for (let pow2 in pow2Constants)
				log2Ops.Add(dag.GetConstant((uint64)pow2.LogBase2, loc, type.Scalar));
			return dag.GetBuildVector(type, loc, log2Ops);
		}
		if (depth >= SelectionDAG.cMaxRecursionDepth)
			return default;
		SDValue CastToVT(EVT newVT, SDValue toCast)
		{
			var toCast;
			// Peek through zero extend. We can't peek through truncates since this
			// function is called on a shift amount. We must ensure that all of the bits
			// above the original shift amount are zeroed by this function.
			while (toCast.Opcode == ISD.ZERO_EXTEND)
				toCast = toCast[0];
			let curVT = toCast.Type;
			if (newVT == curVT)
				return toCast;
			if (newVT.Bits == curVT.Bits)
				return dag.GetBitcast(newVT, toCast);
			return dag.GetZExtOrTrunc(toCast, loc, newVT);
		}
		// log2(X << Y) -> log2(X) + Y
		if (op.Opcode == ISD.SHL)
		{
			// 1 << Y and X nuw/nsw << Y are all non-zero.
			if (assumeNonZero || op.mNode.mFlags.Has(.NoUnsignedWrap) || op.mNode.mFlags.Has(.NoSignedWrap) || SDPattern.IsOneConstant(op[0]))
			{
				let logX = TakeInexpensiveLog2(dag, loc, type, op[0], depth + 1, assumeNonZero);
				if (logX.IsValid)
					return dag.GetNode(ISD.ADD, loc, type, logX, CastToVT(type, op[1]));
			}
		}
		// c ? X : Y -> c ? Log2(X) : Log2(Y)
		SDValue cond = default;
		SDValue tVal = default;
		SDValue fVal = default;
		if (SDMatch(op, m_OneUse(m_SelectLike(m_Value(ref cond), m_Value(ref tVal), m_Value(ref fVal)))))
		{
			let logX = TakeInexpensiveLog2(dag, loc, type, tVal, depth + 1, assumeNonZero);
			if (logX.IsValid)
			{
				let logY = TakeInexpensiveLog2(dag, loc, type, fVal, depth + 1, assumeNonZero);
				if (logY.IsValid)
					return dag.GetSelect(loc, type, cond, logX, logY);
			}
		}
		// log2(umin(X, Y)) -> umin(log2(X), log2(Y))
		// log2(umax(X, Y)) -> umax(log2(X), log2(Y))
		if (((op.Opcode == ISD.UMIN) || (op.Opcode == ISD.UMAX)) && op.HasOneUse)
		{
			// Use AssumeNonZero as false here. Otherwise we can hit case where
			// log2(umax(X, Y)) != umax(log2(X), log2(Y)) (because overflow).
			let logX = TakeInexpensiveLog2(dag, loc, type, op[0], depth + 1, false);
			if (logX.IsValid)
			{
				let logY = TakeInexpensiveLog2(dag, loc, type, op[1], depth + 1, false);
				if (logY.IsValid)
					return dag.GetNode(op.Opcode, loc, type, logX, logY);
			}
		}
		return default;
	}

	/// Determines the LogBase2 value for a non-null input value using the
	/// transform: LogBase2(V) = (EltBits - 1) - ctlz(V).
	SDValue BuildLogBase2(SDValue v, SDLoc loc, bool knownNonZero = false, bool inexpensiveOnly = false, EVT? outVT = default)
	{
		let type = outVT.HasValue ? outVT.Value : v.Type;
		let inexpensiveLogBase2 = TakeInexpensiveLog2(mDAG, loc, type, v, 0, knownNonZero);
		if (inexpensiveLogBase2.IsValid || inexpensiveOnly || !mDAG.IsKnownToBeAPowerOfTwo(v))
			return inexpensiveLogBase2;
		let ctlz = mDAG.GetNode(ISD.CTLZ, loc, type, v);
		let baseValue = mDAG.GetConstant((uint64)(type.ScalarBits - 1), loc, type);
		let logBase2 = mDAG.GetNode(ISD.SUB, loc, type, baseValue, ctlz);
		return logBase2;
	}

	/// Newton iteration for a function: F(X) is X_{i+1} = X_i - F(X_i)/F'(X_i)
	/// For the reciprocal, we need to find the zero of the function:
	///   F(X) = 1/X - A [which has a zero at X = 1/A]
	///     =>
	///   X_{i+1} = X_i (2 - A X_i) = X_i + X_i (1 - A X_i) [this second form
	///     does not require additional intermediate precision]
	/// For the last iteration, put numerator N into it to gain more precision:
	///   Result = N X_i + X_i (N - N A X_i)
	SDValue BuildDivEstimate(SDValue n, SDValue op, SDNodeFlags flags)
	{
		if (mLegalDAG)
			return default;
		// TODO: Handle extended types?
		let type = op.Type;
		if ((type.Scalar != MVT.f16) && (type.Scalar != MVT.f32) && (type.Scalar != MVT.f64))
			return default;
		// If estimates are explicitly disabled for this function, we're done.
		let mf = mDAG.mMF;
		let enabled = mTLI.GetRecipEstimateDivEnabled(type, mf);
		if (enabled == TargetLoweringBase.ReciprocalEstimate.Disabled)
			return default;
		// Estimates may be explicitly enabled for this type with a custom number of
		// refinement steps.
		var iterations = mTLI.GetDivRefinementSteps(type, mf);
		var est = mTLI.GetRecipEstimate(op, mDAG, (int)enabled, ref iterations);
		if (est.IsValid)
		{
			AddToWorklist(est.mNode);
			SDLoc loc = op;
			if (iterations != 0)
			{
				let fpOne = mDAG.GetConstantFP(1.0, loc, type);
				// Newton iterations: Est = Est + Est (N - Arg * Est)
				// If this is the last iteration, also multiply by the numerator.
				for (int i = 0; i < iterations; i++)
				{
					var mulEst = est;
					if (i == (iterations - 1))
					{
						mulEst = mDAG.GetNode(ISD.FMUL, loc, type, n, est, flags);
						AddToWorklist(mulEst.mNode);
					}
					var newEst = mDAG.GetNode(ISD.FMUL, loc, type, op, mulEst, flags);
					AddToWorklist(newEst.mNode);
					newEst = mDAG.GetNode(ISD.FSUB, loc, type, (i == (iterations - 1)) ? n : fpOne, newEst, flags);
					AddToWorklist(newEst.mNode);
					newEst = mDAG.GetNode(ISD.FMUL, loc, type, est, newEst, flags);
					AddToWorklist(newEst.mNode);
					est = mDAG.GetNode(ISD.FADD, loc, type, mulEst, newEst, flags);
					AddToWorklist(est.mNode);
				}
			}
			else
			{
				// If no iterations are available, multiply with N.
				est = mDAG.GetNode(ISD.FMUL, loc, type, est, n, flags);
				AddToWorklist(est.mNode);
			}
			return est;
		}
		return default;
	}

	/// Newton iteration for a function: F(X) is X_{i+1} = X_i - F(X_i)/F'(X_i)
	/// For the reciprocal sqrt, we need to find the zero of the function:
	///   F(X) = 1/X^2 - A [which has a zero at X = 1/sqrt(A)]
	///     =>
	///   X_{i+1} = X_i (1.5 - A X_i^2 / 2)
	/// As a result, we precompute A/2 prior to the iteration loop.
	SDValue BuildSqrtNROneConst(SDValue arg, SDValue est, int iterations, bool reciprocal)
	{
		var est;
		let type = arg.Type;
		SDLoc loc = arg;
		let threeHalves = mDAG.GetConstantFP(1.5, loc, type);
		// We now need 0.5 * Arg which we can write as (1.5 * Arg - Arg) so that
		// this entire sequence requires only one FP constant.
		var halfArg = mDAG.GetNode(ISD.FMUL, loc, type, threeHalves, arg);
		halfArg = mDAG.GetNode(ISD.FSUB, loc, type, halfArg, arg);
		// Newton iterations: Est = Est * (1.5 - HalfArg * Est * Est)
		for (int i = 0; i < iterations; i++)
		{
			var newEst = mDAG.GetNode(ISD.FMUL, loc, type, est, est);
			newEst = mDAG.GetNode(ISD.FMUL, loc, type, halfArg, newEst);
			newEst = mDAG.GetNode(ISD.FSUB, loc, type, threeHalves, newEst);
			est = mDAG.GetNode(ISD.FMUL, loc, type, est, newEst);
		}
		// If non-reciprocal square root is requested, multiply the result by Arg.
		if (!reciprocal)
			est = mDAG.GetNode(ISD.FMUL, loc, type, est, arg);
		return est;
	}

	/// Newton iteration for a function: F(X) is X_{i+1} = X_i - F(X_i)/F'(X_i)
	/// For the reciprocal sqrt, we need to find the zero of the function:
	///   F(X) = 1/X^2 - A [which has a zero at X = 1/sqrt(A)]
	///     =>
	///   X_{i+1} = (-0.5 * X_i) * (A * X_i * X_i + (-3.0))
	SDValue BuildSqrtNRTwoConst(SDValue arg, SDValue est, int iterations, bool reciprocal)
	{
		var est;
		let type = arg.Type;
		SDLoc loc = arg;
		let minusThree = mDAG.GetConstantFP(-3.0, loc, type);
		let minusHalf = mDAG.GetConstantFP(-0.5, loc, type);
		// This routine must enter the loop below to work correctly
		// when (Reciprocal == false).
		// Newton iterations for reciprocal square root:
		// E = (E * -0.5) * ((A * E) * E + -3.0)
		for (int i = 0; i < iterations; i++)
		{
			let ae = mDAG.GetNode(ISD.FMUL, loc, type, arg, est);
			let aee = mDAG.GetNode(ISD.FMUL, loc, type, ae, est);
			let rhs = mDAG.GetNode(ISD.FADD, loc, type, aee, minusThree);
			// When calculating a square root at the last iteration build:
			// S = ((A * E) * -0.5) * ((A * E) * E + -3.0)
			// (notice a common subexpression)
			SDValue lhs = default;
			if (reciprocal || ((i + 1) < iterations))
			{
				// RSQRT: LHS = (E * -0.5)
				lhs = mDAG.GetNode(ISD.FMUL, loc, type, est, minusHalf);
			}
			else
			{
				// SQRT: LHS = (A * E) * -0.5
				lhs = mDAG.GetNode(ISD.FMUL, loc, type, ae, minusHalf);
			}
			est = mDAG.GetNode(ISD.FMUL, loc, type, lhs, rhs);
		}
		return est;
	}

	/// Build code to calculate either rsqrt(Op) or sqrt(Op). In the latter case
	/// Op*rsqrt(Op) is actually computed, so additional postprocessing is needed if
	/// Op can be zero.
	SDValue BuildSqrtEstimateImpl(SDValue op, bool reciprocal)
	{
		if (mLegalDAG)
			return default;
		// TODO: Handle extended types?
		let type = op.Type;
		if ((type.Scalar != MVT.f16) && (type.Scalar != MVT.f32) && (type.Scalar != MVT.f64))
			return default;
		// If estimates are explicitly disabled for this function, we're done.
		let mf = mDAG.mMF;
		let enabled = mTLI.GetRecipEstimateSqrtEnabled(type, mf);
		if (enabled == TargetLoweringBase.ReciprocalEstimate.Disabled)
			return default;
		// Estimates may be explicitly enabled for this type with a custom number of
		// refinement steps.
		var iterations = mTLI.GetSqrtRefinementSteps(type, mf);
		var useOneConstNR = false;
		var est = mTLI.GetSqrtEstimate(op, mDAG, (int)enabled, ref iterations, ref useOneConstNR, reciprocal);
		if (est.IsValid)
		{
			AddToWorklist(est.mNode);
			if (iterations > 0)
				est = useOneConstNR ? BuildSqrtNROneConst(op, est, iterations, reciprocal) : BuildSqrtNRTwoConst(op, est, iterations, reciprocal);
			if (!reciprocal)
			{
				SDLoc loc = op;
				// Try the target specific test first.
				let test = mTLI.GetSqrtInputTest(op, mDAG, mDAG.GetDenormalMode(type));
				// The estimate is now completely wrong if the input was exactly 0.0 or
				// possibly a denormal. Force the answer to 0.0 or value provided by
				// target for those cases.
				est = mDAG.GetSelect(loc, type, test, mTLI.GetSqrtResultForDenormInput(op, mDAG), est);
			}
			return est;
		}
		return default;
	}

	SDValue BuildRsqrtEstimate(SDValue op) => BuildSqrtEstimateImpl(op, true);

	SDValue BuildSqrtEstimate(SDValue op) => BuildSqrtEstimateImpl(op, false);
}
