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
	SDValue FoldExtendVectorInregToExtendOfSubvector(SDNode n, SDLoc loc, TargetLowering tli, SelectionDAG dag, bool legalOperations)
	{
		int32 inregOpcode = n.mOpcode;
		int32 opcode = SelectionDAG.GetExtendOpcode(inregOpcode);
		var src = n[0];
		let type = n.GetType(0);
		let srcVT = type.ChangeVectorElementType(src.Type.Scalar);
		// Profitability check: our operand must be an one-use CONCAT_VECTORS.
		// FIXME: one-use check may be overly restrictive
		if (!src.HasOneUse || (src.Opcode != ISD.CONCAT_VECTORS))
			return default;
		// Profitability check: we must be extending exactly one of it's operands.
		// FIXME: this is probably overly restrictive.
		src = src[0];
		if (src.Type != srcVT)
			return default;
		if (legalOperations && !tli.IsOperationLegal(opcode, type))
			return default;
		return dag.GetNode(opcode, loc, type, src);
	}

	SDValue VisitEXTENDVECTORINREG(SDNode n)
	{
		let n0 = n[0];
		let type = n.GetType(0);
		SDLoc loc = n;
		if (n0.IsUndef)
		{
			// aext_vector_inreg(undef) = undef because the top bits are undefined.
			// {s/z}ext_vector_inreg(undef) = 0 because the top bits must be the same.
			return (n.mOpcode == ISD.ANY_EXTEND_VECTOR_INREG) ? mDAG.GetUndef(type) : mDAG.GetConstant(0, loc, type);
		}
		let res = TryToFoldExtendOfConstant(n, loc, mTLI, mDAG, mLegalTypes);
		if (res.IsValid)
			return res;
		if (SimplifyDemandedVectorElts(SDValue(n, 0)))
			return SDValue(n, 0);
		let r = FoldExtendVectorInregToExtendOfSubvector(n, loc, mTLI, mDAG, mLegalOperations);
		if (r.IsValid)
			return r;
		return default;
	}

	SDValue VisitTRUNCATEUSATU(SDNode n)
	{
		let type = n.GetType(0);
		let n0 = n[0];
		SDValue fpVal = default;
		if (SDMatch(n0, m_FPToUI(m_Value(ref fpVal))) && mDAG.mTLI.ShouldConvertFpToSat(ISD.FP_TO_UINT_SAT, fpVal.Type, type))
			return mDAG.GetNode(ISD.FP_TO_UINT_SAT, n0, type, fpVal, mDAG.GetValueType(type.Scalar));
		return default;
	}

	/// Detect patterns of truncation with unsigned saturation:
	/// (truncate (umin (x, unsigned_max_of_dest_type)) to dest_type).
	/// Return the source value x to be truncated or SDValue() if the pattern was
	/// not matched.
	SDValue DetectUSatUPattern(SDValue inValue, EVT type)
	{
		int numDstBits = type.ScalarBits;
		int numSrcBits = inValue.ScalarBits;
		// Saturation with truncation. We truncate from InVT to VT.
		SDValue min = default;
		let unsignedMax = APInt.AllOnes(numDstBits).ZExt(numSrcBits);
		if (SDMatch(inValue, m_UMin(m_Value(ref min), m_SpecificInt(unsignedMax))))
			return min;
		return default;
	}

	/// Detect patterns of truncation with signed saturation:
	/// (truncate (smin (smax (x, signed_min_of_dest_type),
	///                  signed_max_of_dest_type)) to dest_type)
	/// or:
	/// (truncate (smax (smin (x, signed_max_of_dest_type),
	///                  signed_min_of_dest_type)) to dest_type).
	/// Return the source value to be truncated or SDValue() if the pattern was not
	/// matched.
	SDValue DetectSSatSPattern(SDValue inValue, EVT type)
	{
		int numDstBits = type.ScalarBits;
		int numSrcBits = inValue.ScalarBits;
		// Saturation with truncation. We truncate from InVT to VT.
		SDValue val = default;
		let signedMax = APInt.SignedMax(numDstBits).SExt(numSrcBits);
		let signedMin = APInt.SignedMin(numDstBits).SExt(numSrcBits);
		if (SDMatch(inValue, m_SMin(m_SMax(m_Value(ref val), m_SpecificInt(signedMin)), m_SpecificInt(signedMax))))
			return val;
		if (SDMatch(inValue, m_SMax(m_SMin(m_Value(ref val), m_SpecificInt(signedMax)), m_SpecificInt(signedMin))))
			return val;
		return default;
	}

	/// Detect patterns of truncation with unsigned saturation:
	SDValue DetectSSatUPattern(SDValue inValue, EVT type, SelectionDAG dag, SDLoc loc)
	{
		int numDstBits = type.ScalarBits;
		int numSrcBits = inValue.ScalarBits;
		// Saturation with truncation. We truncate from InVT to VT.
		SDValue val = default;
		let unsignedMax = APInt.AllOnes(numDstBits).ZExt(numSrcBits);
		// Min == 0, Max is unsigned max of destination type.
		if (SDMatch(inValue, m_SMax(m_SMin(m_Value(ref val), m_SpecificInt(unsignedMax)), m_Zero())))
			return val;
		if (SDMatch(inValue, m_SMin(m_SMax(m_Value(ref val), m_Zero()), m_SpecificInt(unsignedMax))))
			return val;
		if (SDMatch(inValue, m_UMin(m_SMax(m_Value(ref val), m_Zero()), m_SpecificInt(unsignedMax))))
			return val;
		return default;
	}

	SDValue FoldToSaturated(SDNode n, ref EVT type, ref SDValue src, ref EVT srcVT, ref SDLoc loc, TargetLowering tli, SelectionDAG dag)
	{
		bool AllowedTruncateSat(int32 opc, EVT srcVT, EVT type) => tli.IsOperationLegalOrCustom(opc, srcVT) && tli.IsTypeDesirableForOp(opc, type);
		if ((src.Opcode == ISD.SMIN) || (src.Opcode == ISD.SMAX))
		{
			if (AllowedTruncateSat(ISD.TRUNCATE_SSAT_S, srcVT, type))
			{
				let sSatVal = DetectSSatSPattern(src, type);
				if (sSatVal.IsValid)
					return dag.GetNode(ISD.TRUNCATE_SSAT_S, loc, type, sSatVal);
			}
			if (AllowedTruncateSat(ISD.TRUNCATE_SSAT_U, srcVT, type))
			{
				let sSatVal = DetectSSatUPattern(src, type, dag, loc);
				if (sSatVal.IsValid)
					return dag.GetNode(ISD.TRUNCATE_SSAT_U, loc, type, sSatVal);
			}
		}
		else if (src.Opcode == ISD.UMIN)
		{
			if (AllowedTruncateSat(ISD.TRUNCATE_SSAT_U, srcVT, type))
			{
				let sSatVal = DetectSSatUPattern(src, type, dag, loc);
				if (sSatVal.IsValid)
					return dag.GetNode(ISD.TRUNCATE_SSAT_U, loc, type, sSatVal);
			}
			if (AllowedTruncateSat(ISD.TRUNCATE_USAT_U, srcVT, type))
			{
				let uSatVal = DetectUSatUPattern(src, type);
				if (uSatVal.IsValid)
					return dag.GetNode(ISD.TRUNCATE_USAT_U, loc, type, uSatVal);
			}
		}
		return default;
	}

	SDValue VisitTRUNCATE(SDNode n)
	{
		var n0 = n[0];
		var type = n.GetType(0);
		var srcVT = n0.Type;
		let isLE = !mDAG.mDataLayout.mBigEndian;
		SDLoc loc = n;
		// trunc(undef) = undef
		if (n0.IsUndef)
			return mDAG.GetUndef(type);
		// fold (truncate (truncate x)) -> (truncate x)
		if (n0.Opcode == ISD.TRUNCATE)
			return mDAG.GetNode(ISD.TRUNCATE, loc, type, n0[0]);
		// fold saturated truncate
		let saturatedTR = FoldToSaturated(n, ref type, ref n0, ref srcVT, ref loc, mTLI, mDAG);
		if (saturatedTR.IsValid)
			return saturatedTR;
		// fold (truncate c1) -> c1
		let c = mDAG.FoldConstantArithmetic(ISD.TRUNCATE, loc, type, SDValue[?](n0));
		if (c.IsValid)
			return c;
		// fold (truncate (ext x)) -> (ext x) or (truncate x) or x
		if ((n0.Opcode == ISD.ZERO_EXTEND) || (n0.Opcode == ISD.SIGN_EXTEND) || (n0.Opcode == ISD.ANY_EXTEND))
		{
			// if the source is smaller than the dest, we still need an extend.
			if (n0[0].Type.BitsLT(type))
			{
				SDNodeFlags flags = default;
				if (n0.Opcode == ISD.ZERO_EXTEND)
					flags = flags.With(.NonNeg, n0.mNode.mFlags.Has(.NonNeg));
				return mDAG.GetNode(n0.Opcode, loc, type, n0[0], flags);
			}
			// if the source is larger than the dest, than we just need the truncate.
			if (n0[0].Type.BitsGT(type))
				return mDAG.GetNode(ISD.TRUNCATE, loc, type, n0[0]);
			// if the source and dest are the same type, we can drop both the extend
			// and the truncate.
			return n0[0];
		}
		// Try to narrow a truncate-of-sext_in_reg to the destination type:
		// trunc (sign_ext_inreg X, iM) to iN --> sign_ext_inreg (trunc X to iN), iM
		if (!mLegalTypes && (n0.Opcode == ISD.SIGN_EXTEND_INREG) && n0.HasOneUse)
		{
			let x = n0[0];
			var extVal = n0[1];
			let extVT = ((VTSDNode)extVal.mNode).mVT;
			if (extVT.BitsLT(type) && mTLI.PreferSextInRegOfTruncate(type, srcVT, extVT))
			{
				let trX = mDAG.GetNode(ISD.TRUNCATE, loc, type, x);
				return mDAG.GetNode(ISD.SIGN_EXTEND_INREG, loc, type, trX, extVal);
			}
		}
		// If this is anyext(trunc), don't fold it, allow ourselves to be folded.
		if (n.HasOneUse && (n.FirstUser.mOpcode == ISD.ANY_EXTEND))
			return default;
		// Fold extract-and-trunc into a narrow extract. For example:
		//   i64 x = EXTRACT_VECTOR_ELT(v2i64 val, i32 1)
		//   i32 y = TRUNCATE(i64 x)
		//        -- becomes --
		//   v16i8 b = BITCAST (v2i64 val)
		//   i8 x = EXTRACT_VECTOR_ELT(v16i8 b, i32 8)
		// Note: We only run this optimization after type legalization (which often
		// creates this pattern) and before operation legalization after which
		// we need to be more careful about the vector instructions that we generate.
		if (mLegalTypes && !mLegalOperations && type.IsScalarInteger && (type != MVT.i1) && n0.mNode.HasOneUse)
		{
			let trTy = n.GetType(0);
			var src = n0;
			// Check for cases where we shift down an upper element before truncation.
			int eltOffset = 0;
			if ((src.Opcode == ISD.SRL) && src[0].mNode.HasOneUse)
			{
				let shAmt = mDAG.GetValidShiftAmount(src);
				if (shAmt.HasValue)
				{
					if ((shAmt.Value % trTy.Bits) == 0)
					{
						src = src[0];
						eltOffset = shAmt.Value / trTy.Bits;
					}
				}
			}
			if (src.Opcode == ISD.EXTRACT_VECTOR_ELT)
			{
				let vecTy = src[0].Type;
				let exTy = src.Type;
				let eltCnt = vecTy.Count;
				int sizeRatio = exTy.Bits / trTy.Bits;
				let newEltCnt = eltCnt * sizeRatio;
				let nvt = EVT.Vector(trTy, newEltCnt, vecTy.IsScalableVector);
				let eltNo = src.mNode[1];
				if ((eltNo.mNode is ConstantSDNode) && IsTypeLegal(nvt))
				{
					int elt = (int)eltNo.mNode.AsZExtValue;
					int index = isLE ? ((elt * sizeRatio) + eltOffset) : (((elt * sizeRatio) + (sizeRatio - 1)) - eltOffset);
					return mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, trTy, mDAG.GetBitcast(nvt, src[0]), mDAG.GetVectorIdxConstant((uint64)index, loc));
				}
			}
		}
		// trunc (select c, a, b) -> select c, (trunc a), (trunc b)
		if ((n0.Opcode == ISD.SELECT) && n0.HasOneUse && mTLI.IsTruncateFree(srcVT, type))
		{
			if (!mLegalOperations || (mTLI.IsOperationLegal(ISD.SELECT, srcVT) && mTLI.IsNarrowingProfitable(n0.mNode, srcVT, type)))
			{
				SDLoc sl = n0;
				let cond = n0[0];
				let truncOp0 = mDAG.GetNode(ISD.TRUNCATE, sl, type, n0[1]);
				let truncOp1 = mDAG.GetNode(ISD.TRUNCATE, sl, type, n0[2]);
				return mDAG.GetNode(ISD.SELECT, loc, type, cond, truncOp0, truncOp1);
			}
		}
		// trunc (shl x, K) -> shl (trunc x), K => K < VT.getScalarSizeInBits()
		if ((n0.Opcode == ISD.SHL) && n0.HasOneUse && (!mLegalOperations || mTLI.IsOperationLegal(ISD.SHL, type)) && mTLI.IsTypeDesirableForOp(ISD.SHL, type))
		{
			var amt = n0[1];
			let known = mDAG.ComputeKnownBits(amt);
			int size = type.ScalarBits;
			if (known.CountMaxActiveBits <= MathExtras.Log2((uint32)size))
			{
				let amtVT = mTLI.GetShiftAmountTy(type, mDAG.mDataLayout);
				let trunc = mDAG.GetNode(ISD.TRUNCATE, loc, type, n0[0]);
				if (amtVT != amt.Type)
				{
					amt = mDAG.GetZExtOrTrunc(amt, loc, amtVT);
					AddToWorklist(amt.mNode);
				}
				return mDAG.GetNode(ISD.SHL, loc, type, trunc, amt);
			}
		}
		let v = FoldSubToUSubSat(type, n0.mNode, loc);
		if (v.IsValid)
			return v;
		let abd = FoldABSToABD(n, loc);
		if (abd.IsValid)
			return abd;
		// Attempt to pre-truncate BUILD_VECTOR sources.
		if ((n0.Opcode == ISD.BUILD_VECTOR) && !mLegalOperations && n0.HasOneUse && mTLI.IsTruncateFree(srcVT.Scalar, type.Scalar) &&
			(!mLegalTypes || mTLI.IsTypeLegal(type.Scalar)))
		{
			let svt = type.Scalar;
			let truncOps = scope List<SDValue>();
			for (let op in n0.mNode.Operands)
			{
				let truncOp = mDAG.GetNode(ISD.TRUNCATE, loc, svt, op);
				truncOps.Add(truncOp);
			}
			return mDAG.GetBuildVector(type, loc, truncOps);
		}
		// trunc (splat_vector x) -> splat_vector (trunc x)
		if ((n0.Opcode == ISD.SPLAT_VECTOR) && (!mLegalTypes || mTLI.IsTypeLegal(type.Scalar)) &&
			(!mLegalOperations || mTLI.IsOperationLegal(ISD.SPLAT_VECTOR, type)))
		{
			let svt = type.Scalar;
			return mDAG.GetSplatVector(type, loc, mDAG.GetNode(ISD.TRUNCATE, loc, svt, n0.mNode[0]));
		}
		// Fold a series of buildvector, bitcast, and truncate if possible.
		// For example fold
		//   (2xi32 trunc (bitcast ((4xi32)buildvector x, x, y, y) 2xi64)) to
		//   (2xi32 (buildvector x, y)).
		if ((mLevel == CombineLevel.AfterLegalizeVectorOps) && type.IsVector && (n0.Opcode == ISD.BITCAST) && n0.HasOneUse &&
			(n0[0].Opcode == ISD.BUILD_VECTOR) && n0[0].HasOneUse)
		{
			let buildVect = n0[0];
			let buildVectEltTy = buildVect.Type.Scalar;
			let truncVecEltTy = type.Scalar;
			// Check that the element types match.
			if (buildVectEltTy == truncVecEltTy)
			{
				// Now we only need to compute the offset of the truncated elements.
				let buildVecNumElts = buildVect.NumOperands;
				let truncVecNumElts = type.Count;
				int truncEltOffset = buildVecNumElts / truncVecNumElts;
				int firstElt = isLE ? 0 : (truncEltOffset - 1);
				let opnds = scope List<SDValue>();
				let e = buildVecNumElts;
				for (var i = firstElt; i < e; i += truncEltOffset)
					opnds.Add(buildVect[i]);
				return mDAG.GetBuildVector(type, loc, opnds);
			}
		}
		// fold (truncate (load x)) -> (smaller load x)
		// fold (truncate (srl (load x), c)) -> (smaller load (x+c/evtbits))
		if (!mLegalTypes || mTLI.IsTypeDesirableForOp(n0.Opcode, type))
		{
			let reduced = ReduceLoadWidth(n);
			if (reduced.IsValid)
				return reduced;
			// Handle the case where the truncated result is at least as wide as the
			// loaded type.
			if (n0.HasOneUse && SDPattern.IsUnindexedLoad(n0.mNode))
			{
				let ln0 = (LoadSDNode)n0.mNode;
				if (ln0.IsSimple && ln0.mMemoryVT.BitsLE(type))
				{
					let newLoad = mDAG.GetExtLoad(ln0.ExtensionType, ln0, type, ln0.Chain, ln0.BasePtr, ln0.mMemoryVT, ln0.mMMO);
					mDAG.ReplaceAllUsesOfValueWith(n0.GetValue(1), newLoad.GetValue(1));
					return newLoad;
				}
			}
		}
		// fold (trunc (concat ... x ...)) -> (concat ..., (trunc x), ...)),
		// where ... are all 'undef'.
		if ((n0.Opcode == ISD.CONCAT_VECTORS) && !mLegalTypes)
		{
			let vts = scope List<EVT>();
			SDValue v = default;
			int idx = 0;
			int numDefs = 0;
			let e = n0.NumOperands;
			for (int i = 0; i != e; i++)
			{
				let x = n0[i];
				if (!x.IsUndef)
				{
					v = x;
					idx = i;
					numDefs++;
				}
				// Stop if more than one members are non-undef.
				if (numDefs > 1)
					break;
				vts.Add(EVT.Vector(type.Scalar, x.Type.Count, x.Type.IsScalableVector));
			}
			if (numDefs == 0)
				return mDAG.GetUndef(type);
			if (numDefs == 1)
			{
				let opnds = scope List<SDValue>();
				let e = vts.Count;
				for (int i = 0; i != e; i++)
				{
					if (i != idx)
					{
						opnds.Add(mDAG.GetUndef(vts[i]));
						continue;
					}
					let nv = mDAG.GetNode(ISD.TRUNCATE, v, vts[i], v);
					AddToWorklist(nv.mNode);
					opnds.Add(nv);
				}
				return mDAG.GetNode(ISD.CONCAT_VECTORS, loc, type, opnds);
			}
		}
		// Fold truncate of a bitcast of a vector to an extract of the low vector
		// element.
		// e.g. trunc (i64 (bitcast v2i32:x)) -> extract_vector_elt v2i32:x, idx
		if ((n0.Opcode == ISD.BITCAST) && !type.IsVector)
		{
			let vecSrc = n0[0];
			let vecSrcVT = vecSrc.Type;
			if (vecSrcVT.IsVector && (vecSrcVT.Scalar == type) && (!mLegalOperations || mTLI.IsOperationLegal(ISD.EXTRACT_VECTOR_ELT, vecSrcVT)))
			{
				int idx = isLE ? 0 : (vecSrcVT.Count - 1);
				return mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, vecSrc, mDAG.GetVectorIdxConstant((uint64)idx, loc));
			}
		}
		// Simplify the operands using demanded-bits information.
		if (SimplifyDemandedBits(SDValue(n, 0)))
			return SDValue(n, 0);
		// fold (truncate (extract_subvector(ext x))) ->
		//      (extract_subvector x)
		// TODO: This can be generalized to cover cases where the truncate and extract
		// do not fully cancel each other out.
		if (!mLegalTypes && (n0.Opcode == ISD.EXTRACT_SUBVECTOR))
		{
			let n00 = n0[0];
			if ((n00.Opcode == ISD.SIGN_EXTEND) || (n00.Opcode == ISD.ZERO_EXTEND) || (n00.Opcode == ISD.ANY_EXTEND))
			{
				if (n00[0].mNode.GetType(0).Scalar == type.Scalar)
					return mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, n0.mNode[0], type, n00[0], n0[1]);
			}
		}
		let newVSel = MatchVSelectOpSizesWithSetCC(n);
		if (newVSel.IsValid)
			return newVSel;
		// Narrow a suitable binary operation with a non-opaque constant operand by
		// moving it ahead of the truncate. This is limited to pre-legalization
		// because targets may prefer a wider type during later combines and invert
		// this transform.
		switch (n0.Opcode)
		{
		case ISD.ADD, ISD.SUB, ISD.MUL, ISD.AND, ISD.OR, ISD.XOR:
			if (!mLegalOperations && n0.HasOneUse && ((n0[0] == n0[1]) || IsConstantOrConstantVector(n0[0], true) || IsConstantOrConstantVector(n0[1], true)))
			{
				// TODO: We already restricted this to pre-legalization, but for vectors
				// we are extra cautious to not create an unsupported operation.
				// Target-specific changes are likely needed to avoid regressions here.
				if (type.IsScalarInteger || mTLI.IsOperationLegal(n0.Opcode, type))
				{
					let narrowL = mDAG.GetNode(ISD.TRUNCATE, loc, type, n0[0]);
					let narrowR = mDAG.GetNode(ISD.TRUNCATE, loc, type, n0[1]);
					SDNodeFlags flags = default;
					// Propagate nuw for sub.
					if ((n0.mNode.mOpcode == ISD.SUB) && n0.mNode.mFlags.Has(.NoUnsignedWrap) &&
						mDAG.MaskedValueIsZero(n0.mNode[0], APInt.BitsSetFrom(srcVT.ScalarBits, type.ScalarBits)))
						flags = flags.With(.NoUnsignedWrap, true);
					return mDAG.GetNode(n0.Opcode, loc, type, narrowL, narrowR, flags);
				}
			}
		case ISD.ADDE, ISD.UADDO_CARRY:
			if (((!mLegalOperations && (n0.Opcode == ISD.UADDO_CARRY)) || mTLI.IsOperationLegal(n0.Opcode, type)) && n0.HasOneUse && !n0.mNode.HasAnyUseOfValue(1))
			{
				let x = mDAG.GetNode(ISD.TRUNCATE, loc, type, n0[0]);
				let y = mDAG.GetNode(ISD.TRUNCATE, loc, type, n0[1]);
				let vts = mDAG.GetVTList(type, n0.mNode.GetType(1));
				return mDAG.GetNode(n0.Opcode, loc, vts, x, y, n0[2]);
			}
		case ISD.USUBSAT:
			if (!mLegalOperations && n0.HasOneUse && (n0[0].Opcode == ISD.ZERO_EXTEND) && (n0[0][0].ScalarBits <= type.ScalarBits) && HasOperation(n0.Opcode, type))
				return GetTruncatedUSUBSAT(type, srcVT, n0[0], n0[1], mDAG, loc);
		case ISD.AVGCEILS, ISD.AVGCEILU:
			if (n0.HasOneUse)
			{
				let op0 = n0[0];
				let op1 = n0[1];
				if (n0.Opcode == ISD.AVGCEILU)
				{
					if (mTLI.IsOperationLegalOrCustom(ISD.AVGCEILS, type) && (op0.Opcode == ISD.SIGN_EXTEND) && (op1.Opcode == ISD.SIGN_EXTEND) && (op0[0].Type == type) &&
						(op1[0].Type == type))
						return mDAG.GetNode(ISD.AVGCEILS, loc, type, op0[0], op1[0]);
				}
				else
				{
					if (mTLI.IsOperationLegalOrCustom(ISD.AVGCEILU, type) && (op0.Opcode == ISD.ZERO_EXTEND) && (op1.Opcode == ISD.ZERO_EXTEND) && (op0[0].Type == type) &&
						(op1[0].Type == type))
						return mDAG.GetNode(ISD.AVGCEILU, loc, type, op0[0], op1[0]);
				}
			}
			fallthrough;
		case ISD.AVGFLOORS, ISD.AVGFLOORU, ISD.ABDS, ISD.ABDU:
			if (!mLegalOperations && n0.HasOneUse && mTLI.IsOperationLegal(n0.Opcode, type))
			{
				let truncVT = type;
				int srcBits = srcVT.ScalarBits;
				int truncBits = truncVT.ScalarBits;
				let a = n0[0];
				let b = n0[1];
				var canFold = false;
				if ((n0.Opcode == ISD.AVGFLOORU) || (n0.Opcode == ISD.AVGCEILU) || (n0.Opcode == ISD.ABDU))
				{
					let upperBits = APInt.BitsSetFrom(srcBits, truncBits);
					canFold = mDAG.MaskedValueIsZero(b, upperBits) && mDAG.MaskedValueIsZero(a, upperBits);
				}
				else
				{
					int neededBits = srcBits - truncBits;
					canFold = (mDAG.ComputeNumSignBits(b) > neededBits) && (mDAG.ComputeNumSignBits(a) > neededBits);
				}
				if (canFold)
				{
					let newA = mDAG.GetNode(ISD.TRUNCATE, loc, truncVT, a);
					let newB = mDAG.GetNode(ISD.TRUNCATE, loc, truncVT, b);
					return mDAG.GetNode(n0.Opcode, loc, truncVT, newA, newB);
				}
			}
		}
		return default;
	}
}
