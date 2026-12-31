// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (combines of extracted elements)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;
using static BeefLLVM.CodeGen.SDPatternMatch;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	static SDValue ScalarizeExtEltFP(SDNode extElt, SelectionDAG dag, X86Subtarget subtarget, DAGCombinerInfo dci)
	{
		let vec = extElt[0];
		let index = extElt[1];
		let type = extElt.GetType(0);
		let vecVT = vec.Type;
		// TODO: If this is a unary/expensive/expand op, allow extraction from a
		// non-zero element because the shuffle+scalar op will be cheaper?
		if (!vec.HasOneUse || !SDPattern.IsNullConstant(index) || (vecVT.Scalar != type))
			return default;
		// Vector FP compares don't fit the pattern of FP math ops (propagate, not
		// extract, the condition code), so deal with those as a special-case.
		if ((vec.Opcode == ISD.SETCC) && (type == MVT.i1))
		{
			let opVT = vec[0].Type.Scalar;
			if ((opVT != MVT.f32) && (opVT != MVT.f64))
				return default;
			// extract (setcc X, Y, CC), 0 --> setcc (extract X, 0), (extract Y, 0), CC
			SDLoc loc = extElt;
			let ext0 = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, opVT, vec[0], index);
			let ext1 = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, opVT, vec[1], index);
			return dag.GetNode(vec.Opcode, loc, type, ext0, ext1, vec[2]);
		}
		if (!((type == MVT.f16) && subtarget.HasFP16) && (type != MVT.f32) && (type != MVT.f64))
			return default;
		// Vector FP selects don't fit the pattern of FP math ops (because the
		// condition has a different type and we have to change the opcode), so deal
		// with those here.
		// FIXME: This is restricted to pre type legalization. If we loosen this we
		// need to convert vector bool to a scalar bool.
		if (dci.IsBeforeLegalize && (vec.Opcode == ISD.VSELECT) && (vec[0].Opcode == ISD.SETCC) && (vec[0][0].Type == vecVT) && (vec[0].Type.Scalar == MVT.i1))
		{
			// ext (sel Cond, X, Y), 0 --> sel (ext Cond, 0), (ext X, 0), (ext Y, 0)
			SDLoc loc = extElt;
			let ext0 = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, vec[0].Type.Scalar, vec[0], index);
			let ext1 = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, vec[1], index);
			let ext2 = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, vec[2], index);
			return dag.GetNode(ISD.SELECT, loc, type, ext0, ext1, ext2);
		}
		// TODO: This switch could include FNEG and the x86-specific FP logic ops
		// (FAND, FANDN, FOR, FXOR). But that may require enhancements to avoid
		// missed load folding and fma+fneg combining.
		switch (vec.Opcode)
		{
		case ISD.FMA, ISD.FMAD, ISD.FADD, ISD.FSUB, ISD.FMUL, ISD.FDIV, ISD.FREM, ISD.FCOPYSIGN, ISD.FMINNUM, ISD.FMAXNUM, ISD.FMINNUM_IEEE, ISD.FMAXNUM_IEEE,
			ISD.FMAXIMUM, ISD.FMINIMUM, ISD.FMAXIMUMNUM, ISD.FMINIMUMNUM, X86ISD.FMAX, X86ISD.FMIN, ISD.FABS, ISD.FSQRT, ISD.FRINT, ISD.FCEIL, ISD.FTRUNC,
			ISD.FNEARBYINT, ISD.FROUNDEVEN, ISD.FROUND, ISD.FFLOOR, X86ISD.FRCP, X86ISD.FRSQRT:
			// extract (fp X, Y, ...), 0 --> fp (extract X, 0), (extract Y, 0), ...
			SDLoc loc = extElt;
			let extOps = scope List<SDValue>();
			for (let op in vec.mNode.Operands)
				extOps.Add(dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, op, index));
			return dag.GetNode(vec.Opcode, loc, type, extOps);
		default:
			return default;
		}
		Runtime.FatalError("All opcodes should return within switch");
	}

	/// Try to convert a vector reduction sequence composed of binops and shuffles
	/// into horizontal ops.
	static SDValue CombineArithReduction(SDNode extElt, SelectionDAG dag, X86Subtarget subtarget)
	{
		// We need at least SSE2 to anything here.
		if (!subtarget.HasSSE2)
			return default;
		int32 opc = 0;
		var rdx = dag.MatchBinOpReduction(extElt, out opc, int32[?](ISD.ADD, ISD.MUL, ISD.FADD), true);
		if (!rdx.IsValid)
			return default;
		let index = extElt[1];
		let type = extElt.GetType(0);
		var vecVT = rdx.Type;
		if (vecVT.Scalar != type)
			return default;
		SDLoc loc = extElt;
		let numElts = vecVT.Count;
		int eltSizeInBits = vecVT.ScalarBits;
		// Extend v4i8/v8i8 vector to v16i8, with undef upper 64-bits.
		SDValue WidenToV16I8(SDValue v, bool zeroExtend)
		{
			var v;
			if (v.Type == MVT.v4i8)
			{
				if (zeroExtend && subtarget.HasSSE41)
				{
					v = dag.GetNode(ISD.INSERT_VECTOR_ELT, loc, MVT.v4i32, dag.GetConstant(0, loc, MVT.v4i32), dag.GetBitcast(MVT.i32, v), dag.GetVectorIdxConstant(0,
						loc));
					return dag.GetBitcast(MVT.v16i8, v);
				}
				v = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v8i8, v, zeroExtend ? dag.GetConstant(0, loc, MVT.v4i8) : dag.GetUndef(MVT.v4i8));
			}
			return dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v16i8, v, dag.GetUndef(MVT.v8i8));
		}
		// vXi8 mul reduction - promote to vXi16 mul reduction.
		if (opc == ISD.MUL)
		{
			if ((type != MVT.i8) || (numElts < 4) || !MathExtras.IsPowerOf2((uint32)numElts))
				return default;
			if (vecVT.Bits >= 128)
			{
				let wideVT = EVT.Vector(MVT.i16, numElts / 2);
				var lo = GetUnpackl(dag, loc, vecVT, rdx, dag.GetUndef(vecVT));
				var hi = GetUnpackh(dag, loc, vecVT, rdx, dag.GetUndef(vecVT));
				lo = dag.GetBitcast(wideVT, lo);
				hi = dag.GetBitcast(wideVT, hi);
				rdx = dag.GetNode(opc, loc, wideVT, lo, hi);
				while (rdx.Bits > 128)
				{
					(lo, hi) = SplitVector(rdx, dag, loc);
					rdx = dag.GetNode(opc, loc, lo.Type, lo, hi);
				}
			}
			else
			{
				rdx = WidenToV16I8(rdx, false);
				rdx = GetUnpackl(dag, loc, MVT.v16i8, rdx, dag.GetUndef(MVT.v16i8));
				rdx = dag.GetBitcast(MVT.v8i16, rdx);
			}
			if (numElts >= 8)
				rdx = dag.GetNode(opc, loc, MVT.v8i16, rdx, dag.GetVectorShuffle(MVT.v8i16, loc, rdx, rdx, int32[?](4, 5, 6, 7, -1, -1, -1, -1)));
			rdx = dag.GetNode(opc, loc, MVT.v8i16, rdx, dag.GetVectorShuffle(MVT.v8i16, loc, rdx, rdx, int32[?](2, 3, -1, -1, -1, -1, -1, -1)));
			rdx = dag.GetNode(opc, loc, MVT.v8i16, rdx, dag.GetVectorShuffle(MVT.v8i16, loc, rdx, rdx, int32[?](1, -1, -1, -1, -1, -1, -1, -1)));
			rdx = dag.GetBitcast(MVT.v16i8, rdx);
			return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, rdx, index);
		}
		// vXi8 add reduction - sub 128-bit vector.
		if ((vecVT == MVT.v4i8) || (vecVT == MVT.v8i8))
		{
			rdx = WidenToV16I8(rdx, true);
			rdx = dag.GetNode(X86ISD.PSADBW, loc, MVT.v2i64, rdx, dag.GetConstant(0, loc, MVT.v16i8));
			rdx = dag.GetBitcast(MVT.v16i8, rdx);
			return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, rdx, index);
		}
		// Must be a >=128-bit vector with pow2 elements.
		if (((vecVT.Bits % 128) != 0) || !MathExtras.IsPowerOf2((uint32)numElts))
			return default;
		// vXi8 add reduction - sum lo/hi halves then use PSADBW.
		if (type == MVT.i8)
		{
			while (rdx.Bits > 128)
			{
				SDValue lo = default;
				SDValue hi = default;
				(lo, hi) = SplitVector(rdx, dag, loc);
				vecVT = lo.Type;
				rdx = dag.GetNode(ISD.ADD, loc, vecVT, lo, hi);
			}
			let hi = dag.GetVectorShuffle(MVT.v16i8, loc, rdx, rdx, int32[?](8, 9, 10, 11, 12, 13, 14, 15, -1, -1, -1, -1, -1, -1, -1, -1));
			rdx = dag.GetNode(ISD.ADD, loc, MVT.v16i8, rdx, hi);
			rdx = dag.GetNode(X86ISD.PSADBW, loc, MVT.v2i64, rdx, GetZeroVector(MVT.v16i8, subtarget, dag, loc));
			rdx = dag.GetBitcast(MVT.v16i8, rdx);
			return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, rdx, index);
		}
		// See if we can use vXi8 PSADBW add reduction for larger zext types.
		// If the source vector values are 0-255, then we can use PSADBW to
		// sum+zext v8i8 subvectors to vXi64, then perform the reduction.
		// TODO: See if its worth avoiding vXi16/i32 truncations?
		if ((opc == ISD.ADD) && (numElts >= 4) && (eltSizeInBits >= 16) && (eltSizeInBits <= 64) && dag.ComputeKnownBits(rdx).MaxValue.ULe(255) &&
			((eltSizeInBits == 16) || (rdx.Opcode == ISD.ZERO_EXTEND) || subtarget.HasAVX512))
		{
			if (rdx.Type == MVT.v8i16)
				rdx = dag.GetNode(X86ISD.PACKUS, loc, MVT.v16i8, rdx, dag.GetUndef(MVT.v8i16));
			else
			{
				let byteVT = vecVT.ChangeVectorElementType(MVT.i8);
				rdx = dag.GetNode(ISD.TRUNCATE, loc, byteVT, rdx);
				if (byteVT.Bits < 128)
					rdx = WidenToV16I8(rdx, true);
			}
			// Build the PSADBW, split as 128/256/512 bits for SSE/AVX2/AVX512BW.
			SDValue PSADBWBuilder(SelectionDAG dag, SDLoc loc, Span<SDValue> ops)
			{
				let type = MVT.Vector(MVT.i64, ops[0].Bits / 64);
				let zero = dag.GetConstant(0, loc, ops[0].Type);
				return dag.GetNode(X86ISD.PSADBW, loc, type, ops[0], zero);
			}
			let sadVT = MVT.Vector(MVT.i64, rdx.Bits / 64);
			rdx = SplitOpsAndApply(dag, subtarget, loc, sadVT, SDValue[?](rdx), scope => PSADBWBuilder);
			// TODO: We could truncate to vXi16/vXi32 before performing the reduction.
			while (rdx.Bits > 128)
			{
				SDValue lo = default;
				SDValue hi = default;
				(lo, hi) = SplitVector(rdx, dag, loc);
				vecVT = lo.Type;
				rdx = dag.GetNode(ISD.ADD, loc, vecVT, lo, hi);
			}
			if (numElts > 8)
			{
				let rdxHi = dag.GetVectorShuffle(MVT.v2i64, loc, rdx, rdx, int32[?](1, -1));
				rdx = dag.GetNode(ISD.ADD, loc, MVT.v2i64, rdx, rdxHi);
			}
			vecVT = MVT.Vector(type.Simple, 128 / type.Bits);
			rdx = dag.GetBitcast(vecVT, rdx);
			return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, rdx, index);
		}
		// Only use (F)HADD opcodes if they aren't microcoded or minimizes codesize.
		if (!ShouldUseHorizontalOp(true, dag, subtarget))
			return default;
		int32 horizOpcode = (opc == ISD.ADD) ? X86ISD.HADD : X86ISD.FHADD;
		// 256-bit horizontal instructions operate on 128-bit chunks rather than
		// across the whole vector, so we need an extract + hop preliminary stage.
		// This is the only step where the operands of the hop are not the same value.
		// TODO: We could extend this to handle 512-bit or even longer vectors.
		if ((((vecVT == MVT.v16i16) || (vecVT == MVT.v8i32)) && subtarget.HasSSSE3) || (((vecVT == MVT.v8f32) || (vecVT == MVT.v4f64)) && subtarget.HasSSE3))
		{
			let numElts = vecVT.Count;
			let hi = Extract128BitVector(rdx, numElts / 2, dag, loc);
			let lo = Extract128BitVector(rdx, 0, dag, loc);
			rdx = dag.GetNode(horizOpcode, loc, lo.Type, hi, lo);
			vecVT = rdx.Type;
		}
		if (!(((vecVT == MVT.v8i16) || (vecVT == MVT.v4i32)) && subtarget.HasSSSE3) && !(((vecVT == MVT.v4f32) || (vecVT == MVT.v2f64)) && subtarget.HasSSE3))
			return default;
		// extract (add (shuf X), X), 0 --> extract (hadd X, X), 0
		let reductionSteps = MathExtras.Log2((uint32)vecVT.Count);
		for (int i = 0; i != reductionSteps; ++i)
			rdx = dag.GetNode(horizOpcode, loc, vecVT, rdx, rdx);
		return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, rdx, index);
	}

	/// Detect vector gather/scatter index generation and convert it from being a
	/// bunch of shuffles and extracts into a somewhat faster sequence.
	/// For i686, the best sequence is apparently storing the value and loading
	/// scalars back, while for x64 we should use 64-bit extracts and shifts.
	static SDValue CombineExtractVectorElt(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let newOp = CombineExtractWithShuffle(n, dag, dci, subtarget);
		if (newOp.IsValid)
			return newOp;
		let inputVector = n[0];
		var eltIdx = n[1];
		let cIdx = eltIdx.mNode as ConstantSDNode;
		let srcVT = inputVector.Type;
		let type = n.GetType(0);
		SDLoc loc = inputVector;
		let isPextr = n.mOpcode != ISD.EXTRACT_VECTOR_ELT;
		let numSrcElts = srcVT.Count;
		int numEltBits = type.ScalarBits;
		let tli = dag.mTLI;
		if ((cIdx != null) && cIdx.APIntValue.UGe((uint64)numSrcElts))
			return isPextr ? dag.GetConstant(0, loc, type) : dag.GetUndef(type);
		// Integer Constant Folding.
		if ((cIdx != null) && type.IsInteger)
		{
			APInt undefVecElts = default;
			let eltBits = scope List<APInt>();
			int vecEltBitWidth = srcVT.ScalarBits;
			if (GetTargetConstantBitsFromNode(inputVector, vecEltBitWidth, ref undefVecElts, eltBits, true, false))
			{
				let idx = cIdx.ZExtValue;
				if (undefVecElts[(int)idx])
					return isPextr ? dag.GetConstant(0, loc, type) : dag.GetUndef(type);
				return dag.GetConstant(eltBits[(int)idx].ZExt(numEltBits), loc, type);
			}
			// Convert extract_element(bitcast(<X x i1>) -> bitcast(extract_subvector()).
			// Improves lowering of bool masks on rust which splits them into byte array.
			if ((inputVector.Opcode == ISD.BITCAST) && ((numEltBits % 8) == 0))
			{
				let src = SDPattern.PeekThroughBitcasts(inputVector);
				if ((src.Type.Scalar == MVT.i1) && tli.IsTypeLegal(src.Type))
				{
					let subVT = MVT.Vector(MVT.i1, numEltBits);
					let sub = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, subVT, src, dag.GetVectorIdxConstant(cIdx.ZExtValue * (uint64)numEltBits, loc));
					return dag.GetBitcast(type, sub);
				}
			}
		}
		if (isPextr)
		{
			if (tli.SimplifyDemandedBits(SDValue(n, 0), APInt.AllOnes(numEltBits), dci))
				return SDValue(n, 0);
			// PEXTR*(PINSR*(v, s, c), c) -> s (with implicit zext handling).
			if (((inputVector.Opcode == X86ISD.PINSRB) || (inputVector.Opcode == X86ISD.PINSRW)) && (inputVector[2] == eltIdx))
			{
				var scl = inputVector[1];
				scl = dag.GetNode(ISD.TRUNCATE, loc, srcVT.Scalar, scl);
				return dag.GetZExtOrTrunc(scl, loc, type);
			}
			// TODO - Remove this once we can handle the implicit zero-extension of
			// X86ISD::PEXTRW/X86ISD::PEXTRB in combinePredicateReduction and
			// combineBasicSADPattern.
			return default;
		}
		// Detect mmx extraction of all bits as a i64. It works better as a bitcast.
		if ((type == MVT.i64) && (srcVT == MVT.v1i64) && (inputVector.Opcode == ISD.BITCAST) && (inputVector[0].Type == MVT.x86mmx) &&
			SDPattern.IsNullConstant(eltIdx) && inputVector.HasOneUse)
			return dag.GetBitcast(type, inputVector);
		// Detect mmx to i32 conversion through a v2i32 elt extract.
		if ((type == MVT.i32) && (srcVT == MVT.v2i32) && (inputVector.Opcode == ISD.BITCAST) && (inputVector[0].Type == MVT.x86mmx) &&
			SDPattern.IsNullConstant(eltIdx) && inputVector.HasOneUse)
			return dag.GetNode(X86ISD.MMX_MOVD2W, loc, MVT.i32, inputVector[0]);
		// Check whether this extract is the root of a sum of absolute differences
		// pattern. This has to be done here because we really want it to happen
		// pre-legalization,
		let sad = CombineBasicSADPattern(n, dag, subtarget);
		if (sad.IsValid)
			return sad;
		let vpdpbusd = CombineVPDPBUSDPattern(n, dag, subtarget);
		if (vpdpbusd.IsValid)
			return vpdpbusd;
		// Attempt to replace an all_of/any_of horizontal reduction with a MOVMSK.
		let cmp = CombinePredicateReduction(n, dag, subtarget);
		if (cmp.IsValid)
			return cmp;
		// Attempt to replace min/max v8i16/v16i8 reductions with PHMINPOSUW.
		let minMax = CombineMinMaxReduction(n, dag, subtarget);
		if (minMax.IsValid)
			return minMax;
		// Attempt to optimize ADD/FADD/MUL reductions with HADD, promotion etc..
		let v = CombineArithReduction(n, dag, subtarget);
		if (v.IsValid)
			return v;
		let v = ScalarizeExtEltFP(n, dag, subtarget, dci);
		if (v.IsValid)
			return v;
		if (cIdx != null)
		{
			let v = CombineExtractFromVectorLoad(n, inputVector.Type, inputVector, cIdx.ZExtValue, loc, dag, dci);
			if (v.IsValid)
				return v;
		}
		// Attempt to extract a i1 element by using MOVMSK to extract the signbits
		// and then testing the relevant element.
		// Note that we only combine extracts on the *same* result number, i.e.
		//   t0 = merge_values a0, a1, a2, a3
		//   i1 = extract_vector_elt t0, Constant:i64<2>
		//   i1 = extract_vector_elt t0, Constant:i64<3>
		// but not
		//   i1 = extract_vector_elt t0:1, Constant:i64<2>
		// since the latter would need its own MOVMSK.
		if (srcVT.Scalar == MVT.i1)
		{
			var isVar = cIdx == null;
			let boolExtracts = scope List<SDNode>();
			let resNo = inputVector.mResNo;
			bool IsBoolExtract(SDNode use)
			{
				if ((use.mOpcode == ISD.EXTRACT_VECTOR_ELT) && (use[0].mResNo == resNo) && (use.GetType(0) == MVT.i1))
				{
					boolExtracts.Add(use);
					isVar |= !(use[1].mNode is ConstantSDNode);
					return true;
				}
				return false;
			}
			// TODO: Can we drop the oneuse check for constant extracts?
			if (AllOf(inputVector.mNode.Users, scope => IsBoolExtract) && (isVar || (boolExtracts.Count > 1)))
			{
				let bcvt = EVT.Integer(numSrcElts);
				let bc = CombineBitcastvxi1(dag, bcvt, inputVector, loc, subtarget);
				if (bc.IsValid)
				{
					for (let use in boolExtracts)
					{
						// extractelement vXi1 X, MaskIdx --> ((movmsk X) & Mask) == Mask
						// Mask = 1 << MaskIdx
						let maskIdx = dag.GetZExtOrTrunc(use[1], loc, MVT.i8);
						let maskBit = dag.GetConstant(1, loc, bcvt);
						let mask = dag.GetNode(ISD.SHL, loc, bcvt, maskBit, maskIdx);
						var res = dag.GetNode(ISD.AND, loc, bcvt, bc, mask);
						res = dag.GetSetCC(loc, MVT.i1, res, mask, CondCode.SETEQ);
						dci.CombineTo(use, res);
					}
					return SDValue(n, 0);
				}
			}
		}
		// Attempt to fold extract(trunc(x),c) -> trunc(extract(x,c)).
		if ((cIdx != null) && (inputVector.Opcode == ISD.TRUNCATE))
		{
			let truncSrc = inputVector[0];
			let truncSVT = truncSrc.Type.Scalar;
			if (dci.IsBeforeLegalize && tli.IsTypeLegal(truncSVT))
			{
				let newExt = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, truncSVT, truncSrc, eltIdx);
				return dag.GetAnyExtOrTrunc(newExt, loc, type);
			}
		}
		return default;
	}

	/// Convert (vXiY *ext(vXi1 bitcast(iX))) to extend_in_reg(broadcast(iX)).
	/// This is more or less the reverse of combineBitcastvxi1.
	static SDValue CombineToExtendBoolVectorInReg(int32 opcode, SDLoc loc, EVT type, SDValue n0, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		if ((opcode != ISD.SIGN_EXTEND) && (opcode != ISD.ZERO_EXTEND) && (opcode != ISD.ANY_EXTEND))
			return default;
		if (!dci.IsBeforeLegalizeOps)
			return default;
		if (!subtarget.HasSSE2 || subtarget.HasAVX512)
			return default;
		let svt = type.Scalar;
		let inSVT = n0.Type.Scalar;
		int eltSizeInBits = svt.Bits;
		// Input type must be extending a bool vector (bit-casted from a scalar
		// integer) to legal integer types.
		if (!type.IsVector)
			return default;
		if ((svt != MVT.i64) && (svt != MVT.i32) && (svt != MVT.i16) && (svt != MVT.i8))
			return default;
		if ((inSVT != MVT.i1) || (n0.Opcode != ISD.BITCAST))
			return default;
		let n00 = n0[0];
		let sclVT = n00.Type;
		if (!sclVT.IsScalarInteger)
			return default;
		SDValue vec = default;
		let shuffleMask = scope List<int32>();
		let numElts = type.Count;
		// Broadcast the scalar integer to the vector elements.
		if (numElts > eltSizeInBits)
		{
			// If the scalar integer is greater than the vector element size, then we
			// must split it down into sub-sections for broadcasting. For example:
			//   i16 -> v16i8 (i16 -> v8i16 -> v16i8) with 2 sub-sections.
			//   i32 -> v32i8 (i32 -> v8i32 -> v32i8) with 4 sub-sections.
			int scale = numElts / eltSizeInBits;
			let broadcastVT = EVT.Vector(sclVT, eltSizeInBits);
			let useBroadcast = subtarget.HasInt256 && (!broadcastVT.Is128BitVector || (n00.mNode is LoadSDNode));
			vec = useBroadcast ? dag.GetSplat(broadcastVT, loc, n00) : dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, broadcastVT, n00);
			vec = dag.GetBitcast(type, vec);
			for (int i = 0; i != scale; ++i)
			{
				int offset = useBroadcast ? (i * eltSizeInBits) : 0;
				shuffleMask.Resize(shuffleMask.Count + (eltSizeInBits), (.)(i + offset));
			}
			vec = dag.GetVectorShuffle(type, loc, vec, vec, shuffleMask);
		}
		else if (subtarget.HasAVX2 && (numElts < eltSizeInBits) && ((sclVT == MVT.i8) || (sclVT == MVT.i16) || (sclVT == MVT.i32)))
		{
			// If we have register broadcast instructions, use the scalar size as the
			// element type for the shuffle. Then cast to the wider element type. The
			// widened bits won't be used, and this might allow the use of a broadcast
			// load.
			let broadcastVT = EVT.Vector(sclVT, (numElts * eltSizeInBits) / numElts);
			vec = dag.GetBitcast(type, dag.GetSplat(broadcastVT, loc, n00));
		}
		else
		{
			// For smaller scalar integers, we can simply any-extend it to the vector
			// element size (we don't care about the upper bits) and broadcast it to all
			// elements.
			vec = dag.GetSplat(type, loc, dag.GetAnyExtOrTrunc(n00, loc, svt));
		}
		// Now, mask the relevant bit in each element.
		let bits = scope List<SDValue>();
		for (int i = 0; i != numElts; ++i)
		{
			int bitIdx = i % eltSizeInBits;
			let bit = APInt.BitsSet(eltSizeInBits, bitIdx, bitIdx + 1);
			bits.Add(dag.GetConstant(bit, loc, svt));
		}
		let bitMask = dag.GetBuildVector(type, loc, bits);
		vec = dag.GetNode(ISD.AND, loc, type, vec, bitMask);
		// Compare against the bitmask and extend the result.
		let ccvt = EVT.Vector(MVT.i1, numElts);
		vec = dag.GetSetCC(loc, ccvt, vec, bitMask, CondCode.SETEQ);
		vec = dag.GetSExtOrTrunc(vec, loc, type);
		// For SEXT, this is now done, otherwise shift the result down for
		// zero-extension.
		if (opcode == ISD.SIGN_EXTEND)
			return vec;
		return dag.GetNode(ISD.SRL, loc, type, vec, dag.GetConstant((uint64)(eltSizeInBits - 1), loc, type));
	}

	/// If both arms of a vector select are concatenated vectors, split the select,
	/// and concatenate the result to eliminate a wide (256-bit) vector instruction:
	///   vselect Cond, (concat T0, T1), (concat F0, F1) -->
	///   concat (vselect (split Cond), T0, F0), (vselect (split Cond), T1, F1)
	static SDValue NarrowVectorSelect(SDNode n, SelectionDAG dag, SDLoc loc, X86Subtarget subtarget)
	{
		int32 opcode = n.mOpcode;
		if ((opcode != X86ISD.BLENDV) && (opcode != ISD.VSELECT))
			return default;
		// TODO: Split 512-bit vectors too?
		let type = n.GetType(0);
		if (!type.Is256BitVector)
			return default;
		// TODO: Split as long as any 2 of the 3 operands are concatenated?
		let cond = n[0];
		let tVal = n[1];
		let fVal = n[2];
		if (!tVal.HasOneUse || !fVal.HasOneUse || !IsFreeToSplitVector(tVal, dag) || !IsFreeToSplitVector(fVal, dag))
			return default;
		SDValue MakeBlend(SelectionDAG dag, SDLoc loc, Span<SDValue> ops) => dag.GetNode(opcode, loc, ops[1].Type, ops);
		return SplitOpsAndApply(dag, subtarget, loc, type, SDValue[?](cond, tVal, fVal), scope => MakeBlend, false);
	}

	static SDValue CombineSelectOfTwoConstants(SDNode n, SelectionDAG dag, SDLoc loc)
	{
		var cond = n[0];
		var lhs = n[1];
		var rhs = n[2];
		var trueC = lhs.mNode as ConstantSDNode;
		var falseC = rhs.mNode as ConstantSDNode;
		if ((trueC == null) || (falseC == null))
			return default;
		// Don't do this for crazy integer types.
		let type = n.GetType(0);
		if (!dag.mTLI.IsTypeLegal(type))
			return default;
		// We're going to use the condition bit in math or logic ops. We could allow
		// this with a wider condition value (post-legalization it becomes an i8),
		// but if nothing is creating selects that late, it doesn't matter.
		if (cond.Type != MVT.i1)
			return default;
		// A power-of-2 multiply is just a shift. LEA also cheaply handles multiply by
		// 3, 5, or 9 with i32/i64, so those get transformed too.
		// TODO: For constants that overflow or do not differ by power-of-2 or small
		// multiplier, convert to 'and' + 'add'.
		let trueVal = trueC.APIntValue;
		let falseVal = falseC.APIntValue;
		// We have a more efficient lowering for "(X == 0) ? Y : -1" using SBB.
		if ((trueVal.IsAllOnes || falseVal.IsAllOnes) && (cond.Opcode == ISD.SETCC) && SDPattern.IsNullConstant(cond[1]))
		{
			let cc = ((CondCodeSDNode)cond[2].mNode).mCondition;
			if ((cc == CondCode.SETEQ) || (cc == CondCode.SETNE))
				return default;
		}
		let diff = trueVal.SSubOv(falseVal, let ov);
		if (ov)
			return default;
		let absDiff = diff.Abs();
		if (absDiff.IsPowerOf2 || (((type == MVT.i32) || (type == MVT.i64)) && ((absDiff == 3) || (absDiff == 5) || (absDiff == 9))))
		{
			// We need a positive multiplier constant for shift/LEA codegen. The 'not'
			// of the condition can usually be folded into a compare predicate, but even
			// without that, the sequence should be cheaper than a CMOV alternative.
			if (trueVal.SLt(falseVal))
			{
				cond = dag.GetNot(loc, cond, MVT.i1);
				Swap!(ref trueC, ref falseC);
			}
			// select Cond, TC, FC --> (zext(Cond) * (TC - FC)) + FC
			var r = dag.GetNode(ISD.ZERO_EXTEND, loc, type, cond);
			// Multiply condition by the difference if non-one.
			if (!absDiff.IsOne)
				r = dag.GetNode(ISD.MUL, loc, type, r, dag.GetConstant(absDiff, loc, type));
			// Add the base if non-zero.
			if (!falseC.IsZero)
				r = dag.GetNode(ISD.ADD, loc, type, r, SDValue(falseC, 0));
			return r;
		}
		return default;
	}

	/// If this is a *dynamic* select (non-constant condition) and we can match
	/// this node with one of the variable blend instructions, restructure the
	/// condition so that blends can use the high (sign) bit of each element.
	/// This function will also call SimplifyDemandedBits on already created
	/// BLENDV to perform additional simplifications.
	static SDValue CombineVSelectToBLENDV(SDNode n, SelectionDAG dag, SDLoc loc, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let cond = n[0];
		if (((n.mOpcode != ISD.VSELECT) && (n.mOpcode != X86ISD.BLENDV)) || SDPattern.IsBuildVectorOfConstants(cond.mNode))
			return default;
		let tli = dag.mTLI;
		int bitWidth = cond.ScalarBits;
		let type = n.GetType(0);
		// We can only handle the cases where VSELECT is directly legal on the
		// subtarget. We custom lower VSELECT nodes with constant conditions and
		// this makes it hard to see whether a dynamic VSELECT will correctly
		// lower, so we both check the operation's status and explicitly handle the
		// cases where a *dynamic* blend will fail even though a constant-condition
		// blend could be custom lowered.
		// FIXME: We should find a better way to handle this class of problems.
		// Potentially, we should combine constant-condition vselect nodes
		// pre-legalization into shuffles and not mark as many types as custom
		// lowered.
		if (!tli.IsOperationLegalOrCustom(ISD.VSELECT, type))
			return default;
		// FIXME: We don't support i16-element blends currently. We could and
		// should support them by making *all* the bits in the condition be set
		// rather than just the high bit and using an i8-element blend.
		if (type.Scalar == MVT.i16)
			return default;
		// Dynamic blending was only available from SSE4.1 onward.
		if (type.Is128BitVector && !subtarget.HasSSE41)
			return default;
		// Byte blends are only available in AVX2
		if ((type == MVT.v32i8) && !subtarget.HasAVX2)
			return default;
		// There are no 512-bit blend instructions that use sign bits.
		if (type.Is512BitVector)
			return default;
		// Don't optimize before the condition has been transformed to a legal type
		// and don't ever optimize vector selects that map to AVX512 mask-registers.
		if ((bitWidth < 8) || (bitWidth > 64))
			return default;
		bool OnlyUsedAsSelectCond(SDValue cond)
		{
			for (let use in cond.mNode.Uses)
			{
				if (((use.mUser.mOpcode != ISD.VSELECT) && (use.mUser.mOpcode != X86ISD.BLENDV)) || (use.OperandNo != 0))
					return false;
			}
			return true;
		}
		let demandedBits = APInt.SignedMin(bitWidth);
		if (OnlyUsedAsSelectCond(cond))
		{
			KnownBits known = default;
			var tlo = TargetLoweringOpt(dag, !dci.IsBeforeLegalize, !dci.IsBeforeLegalizeOps);
			if (!tli.SimplifyDemandedBits(cond, demandedBits, ref known, ref tlo, 0, true))
				return default;
			// If we changed the computation somewhere in the DAG, this change will
			// affect all users of Cond. Update all the nodes so that we do not use
			// the generic VSELECT anymore. Otherwise, we may perform wrong
			// optimizations as we messed with the actual expectation for the vector
			// boolean values.
			for (let u in cond.mNode.Users)
			{
				if (u.mOpcode == X86ISD.BLENDV)
					continue;
				let sb = dag.GetNode(X86ISD.BLENDV, u, u.GetType(0), cond, u[1], u[2]);
				dag.ReplaceAllUsesOfValueWith(SDValue(u, 0), sb);
				dci.AddToWorklist(u);
			}
			dci.CommitTargetLoweringOpt(tlo);
			return SDValue(n, 0);
		}
		// Otherwise we can still at least try to simplify multiple use bits.
		let v = tli.SimplifyMultipleUseDemandedBits(cond, demandedBits, dag);
		if (v.IsValid)
			return dag.GetNode(X86ISD.BLENDV, loc, n.GetType(0), v, n[1], n[2]);
		return default;
	}

	/// Try to match:
	///   (or (and (M, (sub 0, X)), (pandn M, X)))
	/// which is a special case of:
	///   (select M, (sub 0, X), X)
	/// Per:
	/// http://graphics.stanford.edu/~seander/bithacks.html#ConditionalNegate
	/// We know that, if fNegate is 0 or 1:
	///   (fNegate ? -v : v) == ((v ^ -fNegate) + fNegate)
	/// Here, we have a mask, M (all 1s or 0), and, similarly, we know that:
	///   ((M & 1) ? -X : X) == ((X ^ -(M & 1)) + (M & 1))
	///   ( M      ? -X : X) == ((X ^   M     ) + (M & 1))
	/// This lets us transform our vselect to:
	///   (add (xor X, M), (and M, 1))
	/// And further to:
	///   (sub (xor X, M), M)
	static SDValue CombineLogicBlendIntoConditionalNegate(EVT type, SDValue mask, SDValue x, SDValue y, SDLoc loc, SelectionDAG dag, X86Subtarget subtarget)
	{
		let maskVT = mask.Type;
		if ((x.Type != maskVT) || (y.Type != maskVT) || !dag.mTLI.IsOperationLegal(ISD.SUB, maskVT))
			return default;
		SDValue v = default;
		if (!SDMatch(y, m_Neg(m_AllOf(m_Specific(x), m_Value(ref v)))) && !SDMatch(x, m_Neg(m_AllOf(m_Specific(y), m_Value(ref v)))))
			return default;
		var subOp1 = dag.GetNode(ISD.XOR, loc, maskVT, v, mask);
		var subOp2 = mask;
		// If the negate was on the false side of the select, then
		// the operands of the SUB need to be swapped. PR 27251.
		// This is because the pattern being matched above is
		// (vselect M, (sub (0, X), X)  -> (sub (xor X, M), M)
		// but if the pattern matched was
		// (vselect M, X, (sub (0, X))), that is really negation of the pattern
		// above, -(vselect M, (sub 0, X), X), and therefore the replacement
		// pattern also needs to be a negation of the replacement pattern above.
		// And -(sub X, Y) is just sub (Y, X), so swapping the operands of the
		// sub accomplishes the negation of the replacement pattern.
		if (v == y)
			Swap!(ref subOp1, ref subOp2);
		let res = dag.GetNode(ISD.SUB, loc, maskVT, subOp1, subOp2);
		return dag.GetBitcast(type, res);
	}

	static SDValue CommuteSelect(SDNode n, SelectionDAG dag, SDLoc loc, X86Subtarget subtarget)
	{
		if (!subtarget.HasAVX512)
			return default;
		CondCode cc = default;
		SDValue cond = default;
		SDValue x = default;
		SDValue y = default;
		SDValue lhs = default;
		SDValue rhs = default;
		if (!SDMatch(n, m_VSelect(m_AllOf(m_Value(ref cond), m_OneUse(m_SetCC(m_Value(ref x), m_Value(ref y), m_CondCode(ref cc)))), m_Value(ref lhs),
			m_Value(ref rhs))))
			return default;
		if (CanCombineAsMaskOperation(lhs, subtarget) || !CanCombineAsMaskOperation(rhs, subtarget))
			return default;
		// Commute LHS and RHS to create opportunity to select mask instruction.
		// (vselect M, L, R) -> (vselect ~M, R, L)
		let newCC = cc.GetInverse(x.Type);
		cond = dag.GetSetCC(cond, cond.Type, x, y, newCC);
		return dag.GetSelect(loc, lhs.Type, cond, rhs, lhs);
	}

	/// Do target-specific dag combines on SELECT and VSELECT nodes.
	static SDValue CombineSelect(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		SDLoc loc = n;
		var cond = n[0];
		var lhs = n[1];
		var rhs = n[2];
		// Try simplification again because we use this function to optimize
		// BLENDV nodes that are not handled by the generic combiner.
		let v = dag.SimplifySelect(cond, lhs, rhs);
		if (v.IsValid)
			return v;
		// When avx512 is available the lhs operand of select instruction can be
		// folded with mask instruction, while the rhs operand can't. Commute the
		// lhs and rhs of the select instruction to create the opportunity of
		// folding.
		let v = CommuteSelect(n, dag, loc, subtarget);
		if (v.IsValid)
			return v;
		let type = lhs.Type;
		let condVT = cond.Type;
		let tli = dag.mTLI;
		let condConstantVector = SDPattern.IsBuildVectorOfConstants(cond.mNode);
		int eltBitWidth = type.ScalarBits;
		// Attempt to combine (select M, (sub 0, X), X) -> (sub (xor X, M), M).
		// Limit this to cases of non-constant masks that createShuffleMaskFromVSELECT
		// can't catch, plus vXi8 cases where we'd likely end up with BLENDV.
		if (condVT.IsVector && condVT.IsInteger && (condVT.ScalarBits == type.ScalarBits) && (!condConstantVector || (condVT.Scalar == MVT.i8)) &&
			(dag.ComputeNumSignBits(cond) == condVT.ScalarBits))
		{
			let v = CombineLogicBlendIntoConditionalNegate(type, cond, rhs, lhs, loc, dag, subtarget);
			if (v.IsValid)
				return v;
		}
		// If the sign bit is known then BLENDV can be folded away.
		if (n.mOpcode == X86ISD.BLENDV)
		{
			let knownCond = dag.ComputeKnownBits(cond);
			if (knownCond.IsNegative)
				return lhs;
			if (knownCond.IsNonNegative)
				return rhs;
		}
		if ((n.mOpcode == ISD.VSELECT) || (n.mOpcode == X86ISD.BLENDV))
		{
			let condMask = scope List<int32>();
			if (CreateShuffleMaskFromVSELECT(condMask, cond, n.mOpcode == X86ISD.BLENDV))
			{
				// Convert vselects with constant condition into shuffles.
				if (dci.IsBeforeLegalizeOps)
					return dag.GetVectorShuffle(type, loc, lhs, rhs, condMask);
				// fold vselect(cond, pshufb(x), pshufb(y)) -> or (pshufb(x), pshufb(y))
				// by forcing the unselected elements to zero.
				// TODO: Can we handle more shuffles with this?
				if (lhs.HasOneUse && rhs.HasOneUse)
				{
					let lhsOps = scope List<SDValue>();
					let rhsOps = scope List<SDValue>();
					let lhsMask = scope List<int32>();
					let rhsMask = scope List<int32>();
					let byteMask = scope List<int32>();
					let lhsShuf = SDPattern.PeekThroughOneUseBitcasts(lhs);
					let rhsShuf = SDPattern.PeekThroughOneUseBitcasts(rhs);
					if ((lhsShuf.Opcode == X86ISD.PSHUFB) && (rhsShuf.Opcode == X86ISD.PSHUFB) && VectorUtils.ScaleShuffleMaskElts(type.Bits / 8, condMask, byteMask) &&
						GetTargetShuffleMask(lhsShuf, true, lhsOps, lhsMask) && GetTargetShuffleMask(rhsShuf, true, rhsOps, rhsMask))
					{
						for (int i < byteMask.Count)
						{
							let m = byteMask[i];
							// getConstVector sets negative shuffle mask values as undef, so
							// ensure we hardcode cSentinelZero values to zero (0x80).
							if (m < byteMask.Count)
							{
								lhsMask[i] = IsUndefOrZero(lhsMask[i]) ? 0x80 : lhsMask[i];
								rhsMask[i] = 0x80;
							}
							else
							{
								lhsMask[i] = 0x80;
								rhsMask[i] = IsUndefOrZero(rhsMask[i]) ? 0x80 : rhsMask[i];
							}
						}
						let byteVT = lhsShuf.SimpleType;
						lhs = dag.GetNode(X86ISD.PSHUFB, loc, byteVT, lhsOps[0], GetConstVector(lhsMask, byteVT, dag, loc, true));
						rhs = dag.GetNode(X86ISD.PSHUFB, loc, byteVT, rhsOps[0], GetConstVector(rhsMask, byteVT, dag, loc, true));
						return dag.GetBitcast(type, dag.GetNode(ISD.OR, loc, byteVT, lhs, rhs));
					}
				}
				// Attempt to combine as shuffle.
				let op = SDValue(n, 0);
				let res = CombineX86ShufflesRecursively(op, dag, subtarget);
				if (res.IsValid)
					return res;
			}
		}
		// If we have SSE[12] support, try to form min/max nodes. SSE min/max
		// instructions match the semantics of the common C idiom x<y?x:y but not
		// x<=y?x:y, because of how they handle negative zero (which can be
		// ignored in unsafe-math mode).
		// We also try to create v2f32 min/max nodes, which we later widen to v4f32.
		if (((cond.Opcode == ISD.SETCC) || (cond.Opcode == ISD.STRICT_FSETCCS)) && type.IsFloatingPoint && (type != MVT.f80) && (type != MVT.f128) &&
			!IsSoftF16(type, subtarget) && (tli.IsTypeLegal(type) || (type == MVT.v2f32)) && (((type != MVT.v8f16) &&
			(type != MVT.v16f16)) || subtarget.HasVLX) && (subtarget.HasSSE2 || (subtarget.HasSSE1 && (type.Scalar == MVT.f32))))
		{
			let isStrict = cond.mNode.IsStrictFPOpcode;
			let cc = ((CondCodeSDNode)(cond[isStrict ? 3 : 2]).mNode).mCondition;
			let op0 = cond[isStrict ? 1 : 0];
			let op1 = cond[isStrict ? 2 : 1];
			int32 opcode = 0;
			// Check for x CC y ? x : y.
			if (dag.IsEqualTo(lhs, op0) && dag.IsEqualTo(rhs, op1))
			{
				switch (cc)
				{
				case CondCode.SETULT:
					if (!dag.IsKnownNeverNaN(lhs) || !dag.IsKnownNeverNaN(rhs))
					{
						if ((!dag.mTLI.mTM.mOptions.mNoSignedZerosFPMath) && !(dag.IsKnownNeverZeroFloat(lhs) || dag.IsKnownNeverZeroFloat(rhs)))
							break;
						Swap!(ref lhs, ref rhs);
					}
					opcode = X86ISD.FMIN;
				case CondCode.SETOLE:
					if ((!dag.mTLI.mTM.mOptions.mNoSignedZerosFPMath) && !dag.IsKnownNeverZeroFloat(lhs) && !dag.IsKnownNeverZeroFloat(rhs))
						break;
					opcode = X86ISD.FMIN;
				case CondCode.SETULE:
					Swap!(ref lhs, ref rhs);
					fallthrough;
				case CondCode.SETOLT, CondCode.SETLT, CondCode.SETLE:
					opcode = X86ISD.FMIN;
				case CondCode.SETOGE:
					if ((!dag.mTLI.mTM.mOptions.mNoSignedZerosFPMath) && !dag.IsKnownNeverZeroFloat(lhs) && !dag.IsKnownNeverZeroFloat(rhs))
						break;
					opcode = X86ISD.FMAX;
				case CondCode.SETUGT:
					if (!dag.IsKnownNeverNaN(lhs) || !dag.IsKnownNeverNaN(rhs))
					{
						if ((!dag.mTLI.mTM.mOptions.mNoSignedZerosFPMath) && !(dag.IsKnownNeverZeroFloat(lhs) || dag.IsKnownNeverZeroFloat(rhs)))
							break;
						Swap!(ref lhs, ref rhs);
					}
					opcode = X86ISD.FMAX;
				case CondCode.SETUGE:
					Swap!(ref lhs, ref rhs);
					fallthrough;
				case CondCode.SETOGT, CondCode.SETGT, CondCode.SETGE:
					opcode = X86ISD.FMAX;
				default:
					break;
				}
				// Check for x CC y ? y : x -- a min/max with reversed arms.
			}
			else if (dag.IsEqualTo(lhs, op1) && dag.IsEqualTo(rhs, op0))
			{
				switch (cc)
				{
				case CondCode.SETOGE:
					if ((!dag.mTLI.mTM.mOptions.mNoSignedZerosFPMath) && !(dag.IsKnownNeverZeroFloat(lhs) || dag.IsKnownNeverZeroFloat(rhs)))
					{
						if (!dag.IsKnownNeverNaN(lhs) || !dag.IsKnownNeverNaN(rhs))
							break;
						Swap!(ref lhs, ref rhs);
					}
					opcode = X86ISD.FMIN;
				case CondCode.SETUGT:
					if (!dag.IsKnownNeverNaN(lhs) || !dag.IsKnownNeverNaN(rhs))
						break;
					opcode = X86ISD.FMIN;
				case CondCode.SETUGE:
					Swap!(ref lhs, ref rhs);
					fallthrough;
				case CondCode.SETOGT, CondCode.SETGT, CondCode.SETGE:
					opcode = X86ISD.FMIN;
				case CondCode.SETULT:
					if (!dag.IsKnownNeverNaN(lhs) || !dag.IsKnownNeverNaN(rhs))
						break;
					opcode = X86ISD.FMAX;
				case CondCode.SETOLE:
					if ((!dag.mTLI.mTM.mOptions.mNoSignedZerosFPMath) && !dag.IsKnownNeverZeroFloat(lhs) && !dag.IsKnownNeverZeroFloat(rhs))
					{
						if (!dag.IsKnownNeverNaN(lhs) || !dag.IsKnownNeverNaN(rhs))
							break;
						Swap!(ref lhs, ref rhs);
					}
					opcode = X86ISD.FMAX;
				case CondCode.SETULE:
					Swap!(ref lhs, ref rhs);
					fallthrough;
				case CondCode.SETOLT, CondCode.SETLT, CondCode.SETLE:
					opcode = X86ISD.FMAX;
				default:
					break;
				}
			}
			if (opcode != 0)
			{
				if (isStrict)
				{
					let ret = dag.GetNode((opcode == X86ISD.FMIN) ? X86ISD.STRICT_FMIN : X86ISD.STRICT_FMAX, loc, EVT[?](n.GetType(0), MVT.Other), SDValue[?](cond[0], lhs,
						rhs));
					dag.ReplaceAllUsesOfValueWith(cond.GetValue(1), ret.GetValue(1));
					return ret;
				}
				return dag.GetNode(opcode, loc, n.GetType(0), lhs, rhs);
			}
		}
		// Some mask scalar intrinsics rely on checking if only one bit is set
		// and implement it in C code like this:
		// A[0] = (U & 1) ? A[0] : W[0];
		// This creates some redundant instructions that break pattern matching.
		// fold (select (setcc (and (X, 1), 0, seteq), Y, Z)) -> select(and(X, 1),Z,Y)
		if (subtarget.HasAVX512 && (n.mOpcode == ISD.SELECT) && (cond.Opcode == ISD.SETCC) && ((type == MVT.f32) || (type == MVT.f64)))
		{
			let cc = ((CondCodeSDNode)cond[2].mNode).mCondition;
			var andNode = cond[0];
			if ((andNode.Opcode == ISD.AND) && (cc == CondCode.SETEQ) && SDPattern.IsNullConstant(cond[1]) && SDPattern.IsOneConstant(andNode[1]))
			{
				// LHS and RHS swapped due to
				// setcc outputting 1 when AND resulted in 0 and vice versa.
				andNode = dag.GetZExtOrTrunc(andNode, loc, MVT.i8);
				return dag.GetNode(ISD.SELECT, loc, type, andNode, rhs, lhs);
			}
		}
		// v16i8 (select v16i1, v16i8, v16i8) does not have a proper
		// lowering on KNL. In this case we convert it to
		// v16i8 (select v16i8, v16i8, v16i8) and use AVX instruction.
		// The same situation all vectors of i8 and i16 without BWI.
		// Make sure we extend these even before type legalization gets a chance to
		// split wide vectors.
		// Since SKX these selects have a proper lowering.
		if (subtarget.HasAVX512 && !subtarget.HasBWI && condVT.IsVector && (condVT.Scalar == MVT.i1) && ((type.Scalar == MVT.i8) || (type.Scalar == MVT.i16)))
		{
			cond = dag.GetNode(ISD.SIGN_EXTEND, loc, type, cond);
			return dag.GetNode(n.mOpcode, loc, type, cond, lhs, rhs);
		}
		// AVX512 - Extend select to merge with target shuffle.
		// select(mask, extract_subvector(shuffle(x)), y) -->
		// extract_subvector(select(widen(mask), shuffle(x), widen(y)))
		// TODO - support non target shuffles as well with canCombineAsMaskOperation.
		if (subtarget.HasAVX512 && condVT.IsVector && (condVT.Scalar == MVT.i1))
		{
			bool SelectableOp(SDValue op, SDValue alt) => (op.Opcode == ISD.EXTRACT_SUBVECTOR) && IsTargetShuffle(op[0].Opcode) &&
				SDPattern.IsNullConstant(op[1]) && tli.IsTypeLegal(op[0].Type) && op.HasOneUse && op[0].HasOneUse &&
				((op[0].Opcode != X86ISD.VPERMV3) || SDPattern.IsBuildVectorAllZeros(alt.mNode));
			let selectableLHS = SelectableOp(lhs, rhs);
			let selectableRHS = SelectableOp(rhs, lhs);
			if (selectableLHS || selectableRHS)
			{
				let srcVT = selectableLHS ? lhs[0].Type : rhs[0].Type;
				let srcCondVT = srcVT.ChangeVectorElementType(MVT.i1);
				lhs = InsertSubVector(dag.GetUndef(srcVT), lhs, 0, dag, loc, type.Bits);
				rhs = InsertSubVector(dag.GetUndef(srcVT), rhs, 0, dag, loc, type.Bits);
				cond = dag.GetNode(ISD.INSERT_SUBVECTOR, loc, srcCondVT, dag.GetUndef(srcCondVT), cond, dag.GetVectorIdxConstant(0, loc));
				let res = dag.GetSelect(loc, srcVT, cond, lhs, rhs);
				return ExtractSubVector(res, 0, dag, loc, type.Bits);
			}
		}
		let v = CombineSelectOfTwoConstants(n, dag, loc);
		if (v.IsValid)
			return v;
		if ((n.mOpcode == ISD.SELECT) && (cond.Opcode == ISD.SETCC) && cond.HasOneUse)
		{
			let condVT = cond.Type;
			let cond0 = cond[0];
			let cond1 = cond[1];
			let cc = ((CondCodeSDNode)cond[2].mNode).mCondition;
			// Canonicalize min/max:
			// (x > 0) ? x : 0 -> (x >= 0) ? x : 0
			// (x < -1) ? x : -1 -> (x <= -1) ? x : -1
			// This allows use of COND_S / COND_NS (see TranslateX86CC) which eliminates
			// the need for an extra compare against zero. e.g.
			// (a - b) > 0 : (a - b) ? 0 -> (a - b) >= 0 : (a - b) ? 0
			// subl   %esi, %edi
			// testl  %edi, %edi
			// movl   $0, %eax
			// cmovgl %edi, %eax
			// =>
			// xorl   %eax, %eax
			// subl   %esi, $edi
			// cmovsl %eax, %edi
			// We can also canonicalize
			//  (x s> 1) ? x : 1 -> (x s>= 1) ? x : 1 -> (x s> 0) ? x : 1
			//  (x u> 1) ? x : 1 -> (x u>= 1) ? x : 1 -> (x != 0) ? x : 1
			// This allows the use of a test instruction for the compare.
			if ((lhs == cond0) && (rhs == cond1))
			{
				if (((cc == CondCode.SETGT) && (SDPattern.IsNullConstant(rhs) || SDPattern.IsOneConstant(rhs))) || ((cc == CondCode.SETLT) &&
					SDPattern.IsAllOnesConstant(rhs)))
				{
					let newCC = (cc == CondCode.SETGT) ? CondCode.SETGE : CondCode.SETLE;
					cond = dag.GetSetCC(cond, condVT, cond0, cond1, newCC);
					return dag.GetSelect(loc, type, cond, lhs, rhs);
				}
				if ((cc == CondCode.SETUGT) && SDPattern.IsOneConstant(rhs))
				{
					let newCC = CondCode.SETUGE;
					cond = dag.GetSetCC(cond, condVT, cond0, cond1, newCC);
					return dag.GetSelect(loc, type, cond, lhs, rhs);
				}
			}
			// Similar to DAGCombine's select(or(CC0,CC1),X,Y) fold but for legal types.
			// fold eq + gt/lt nested selects into ge/le selects
			// select (cmpeq Cond0, Cond1), LHS, (select (cmpugt Cond0, Cond1), LHS, Y)
			// --> (select (cmpuge Cond0, Cond1), LHS, Y)
			// select (cmpslt Cond0, Cond1), LHS, (select (cmpeq Cond0, Cond1), LHS, Y)
			// --> (select (cmpsle Cond0, Cond1), LHS, Y)
			// .. etc ..
			if ((rhs.Opcode == ISD.SELECT) && (rhs[1] == lhs) && (rhs[0].Opcode == ISD.SETCC))
			{
				let innerSetCC = rhs[0];
				let innerCC = ((CondCodeSDNode)innerSetCC[2].mNode).mCondition;
				if (((cc == CondCode.SETEQ) || (innerCC == CondCode.SETEQ)) && (cond0 == innerSetCC[0]) && (cond1 == innerSetCC[1]))
				{
					CondCode newCC = default;
					switch ((cc == CondCode.SETEQ) ? innerCC : cc)
					{
					// clang-format off
					case CondCode.SETGT:
						newCC = CondCode.SETGE;
					case CondCode.SETLT:
						newCC = CondCode.SETLE;
					case CondCode.SETUGT:
						newCC = CondCode.SETUGE;
					case CondCode.SETULT:
						newCC = CondCode.SETULE;
					default:
						newCC = CondCode.SETCC_INVALID;
					// clang-format on
					}
					if (newCC != CondCode.SETCC_INVALID)
					{
						cond = dag.GetSetCC(loc, condVT, cond0, cond1, newCC);
						return dag.GetSelect(loc, type, cond, lhs, rhs[2]);
					}
				}
			}
		}
		// Check if the first operand is all zeros and Cond type is vXi1.
		// If this an avx512 target we can improve the use of zero masking by
		// swapping the operands and inverting the condition.
		if ((n.mOpcode == ISD.VSELECT) && cond.HasOneUse && subtarget.HasAVX512 && (condVT.Scalar == MVT.i1) && SDPattern.IsBuildVectorAllZeros(lhs.mNode) &&
			!SDPattern.IsBuildVectorAllZeros(rhs.mNode))
		{
			// Invert the cond to not(cond) : xor(op,allones)=not(op)
			let condNew = dag.GetNot(loc, cond, condVT);
			// Vselect cond, op1, op2 = Vselect not(cond), op2, op1
			return dag.GetSelect(loc, type, condNew, rhs, lhs);
		}
		// Attempt to convert a (vXi1 bitcast(iX Cond)) selection mask before it might
		// get split by legalization.
		if ((n.mOpcode == ISD.VSELECT) && (cond.Opcode == ISD.BITCAST) && (condVT.Scalar == MVT.i1) && tli.IsTypeLegal(type.Scalar))
		{
			let extCondVT = type.ChangeVectorElementTypeToInteger();
			var extCond = CombineToExtendBoolVectorInReg(ISD.SIGN_EXTEND, loc, extCondVT, cond, dag, dci, subtarget);
			if (extCond.IsValid)
			{
				extCond = dag.GetNode(ISD.TRUNCATE, loc, condVT, extCond);
				return dag.GetSelect(loc, type, extCond, lhs, rhs);
			}
		}
		// Exploits AVX2 VSHLV/VSRLV instructions for efficient unsigned vector shifts
		// with out-of-bounds clamping.
		// Unlike general shift instructions (SHL/SRL), AVX2's VSHLV/VSRLV handle
		// shift amounts exceeding the element bitwidth. VSHLV/VSRLV clamps the amount
		// to bitwidth-1 for unsigned shifts, effectively performing a maximum left
		// shift of bitwidth-1 positions. and returns zero for unsigned right shifts
		// exceeding bitwidth-1.
		if (n.mOpcode == ISD.VSELECT)
		{
			// fold select(icmp_ult(amt,BW),shl(x,amt),0) -> avx2 psllv(x,amt)
			// fold select(icmp_ult(amt,BW),srl(x,amt),0) -> avx2 psrlv(x,amt)
			if (((lhs.Opcode == ISD.SRL) || (lhs.Opcode == ISD.SHL)) && SupportedVectorVarShift(type, subtarget, lhs.Opcode) &&
				SDPattern.IsConstantSplatVectorAllZeros(rhs.mNode) && SDMatch(cond, m_SetCC(m_Specific(lhs[1]), m_SpecificInt((uint64)type.ScalarBits),
				m_SpecificCondCode(CondCode.SETULT))))
				return dag.GetNode((lhs.Opcode == ISD.SRL) ? X86ISD.VSRLV : X86ISD.VSHLV, loc, type, lhs[0], lhs[1]);
			// fold select(icmp_uge(amt,BW),0,shl(x,amt)) -> avx2 psllv(x,amt)
			// fold select(icmp_uge(amt,BW),0,srl(x,amt)) -> avx2 psrlv(x,amt)
			if (((rhs.Opcode == ISD.SRL) || (rhs.Opcode == ISD.SHL)) && SupportedVectorVarShift(type, subtarget, rhs.Opcode) &&
				SDPattern.IsConstantSplatVectorAllZeros(lhs.mNode) && SDMatch(cond, m_SetCC(m_Specific(rhs[1]), m_SpecificInt((uint64)type.ScalarBits),
				m_SpecificCondCode(CondCode.SETUGE))))
				return dag.GetNode((rhs.Opcode == ISD.SRL) ? X86ISD.VSRLV : X86ISD.VSHLV, loc, type, rhs[0], rhs[1]);
		}
		// Early exit check
		if (!tli.IsTypeLegal(type) || IsSoftF16(type, subtarget))
			return default;
		let v = CombineVSelectToBLENDV(n, dag, loc, dci, subtarget);
		if (v.IsValid)
			return v;
		let v = NarrowVectorSelect(n, dag, loc, subtarget);
		if (v.IsValid)
			return v;
		// select(~Cond, X, Y) -> select(Cond, Y, X)
		if (condVT.Scalar != MVT.i1)
		{
			let condNot = IsNOT(cond, dag);
			if (condNot.IsValid)
				return dag.GetNode(n.mOpcode, loc, type, dag.GetBitcast(condVT, condNot), rhs, lhs);
			// select(pcmpeq(and(X,Pow2),0),A,B) -> select(pcmpeq(and(X,Pow2),Pow2),B,A)
			if ((cond.Opcode == X86ISD.PCMPEQ) && (cond[0].Opcode == ISD.AND) && SDPattern.IsBuildVectorAllZeros(cond[1].mNode) &&
				IsConstantPowerOf2(cond[0][1], cond.ScalarBits, true) && cond.HasOneUse)
			{
				cond = dag.GetNode(X86ISD.PCMPEQ, loc, condVT, cond[0], cond[0][1]);
				return dag.GetNode(n.mOpcode, loc, type, cond, rhs, lhs);
			}
			// pcmpgt(X, -1) -> pcmpgt(0, X) to help select/blendv just use the
			// signbit.
			if ((cond.Opcode == X86ISD.PCMPGT) && SDPattern.IsBuildVectorAllOnes(cond[1].mNode) && cond.HasOneUse)
			{
				cond = dag.GetNode(X86ISD.PCMPGT, loc, condVT, dag.GetConstant(0, loc, condVT), cond[0]);
				return dag.GetNode(n.mOpcode, loc, type, cond, rhs, lhs);
			}
		}
		// Try to optimize vXi1 selects if both operands are either all constants or
		// bitcasts from scalar integer type. In that case we can convert the operands
		// to integer and use an integer select which will be converted to a CMOV.
		// We need to take a little bit of care to avoid creating an i64 type after
		// type legalization.
		if ((n.mOpcode == ISD.SELECT) && type.IsVector && (type.Scalar == MVT.i1) && (dci.IsBeforeLegalize || ((type != MVT.v64i1) || subtarget.Is64Bit)))
		{
			let intVT = EVT.Integer(type.Count);
			if (dci.IsBeforeLegalize || tli.IsTypeLegal(intVT))
			{
				let lhsIsConst = SDPattern.IsBuildVectorOfConstants(lhs.mNode);
				let rhsIsConst = SDPattern.IsBuildVectorOfConstants(rhs.mNode);
				if ((lhsIsConst || ((lhs.Opcode == ISD.BITCAST) && (lhs[0].Type == intVT))) && (rhsIsConst || ((rhs.Opcode == ISD.BITCAST) && (rhs[0].Type == intVT))))
				{
					if (lhsIsConst)
						lhs = CombinevXi1ConstantToInteger(lhs, dag);
					else
						lhs = lhs[0];
					if (rhsIsConst)
						rhs = CombinevXi1ConstantToInteger(rhs, dag);
					else
						rhs = rhs[0];
					let select = dag.GetSelect(loc, intVT, cond, lhs, rhs);
					return dag.GetBitcast(type, select);
				}
			}
		}
		// If this is "((X & C) == 0) ? Y : Z" and C is a constant mask vector of
		// single bits, then invert the predicate and swap the select operands.
		// This can lower using a vector shift bit-hack rather than mask and compare.
		if (dci.IsBeforeLegalize && !subtarget.HasAVX512 && (n.mOpcode == ISD.VSELECT) && (cond.Opcode == ISD.SETCC) && cond.HasOneUse &&
			(condVT.Scalar == MVT.i1) && (cond[0].Opcode == ISD.AND) && SDPattern.IsNullOrNullSplat(cond[1]) &&
			(((CondCodeSDNode)cond[2].mNode).mCondition == CondCode.SETEQ) && (cond[0].ScalarBits == eltBitWidth))
		{
			// The 'and' mask must be composed of power-of-2 constants.
			let and = cond[0];
			let mask = and[1];
			let mskVT = mask.Type;
			let c = SDPattern.IsConstOrConstSplat(mask);
			if ((c != null) && c.APIntValue.IsPowerOf2)
			{
				// vselect (X & C == 0), LHS, RHS --> vselect (X & C != 0), RHS, LHS
				let notCond = dag.GetSetCC(loc, condVT, and, cond[1], CondCode.SETNE);
				return dag.GetSelect(loc, type, notCond, rhs, lhs);
			}
			// If we have a non-splat but still powers-of-2 mask, AVX1 can use pmulld
			// and AVX2 can use vpsllv{dq}. 8-bit lacks a proper shift or multiply.
			// 16-bit lacks a proper blendv.
			// TODO: Can we merge this into the LowerVSETCC handling of uniform masks?
			let canShiftBlend = tli.IsTypeLegal(type) && ((subtarget.HasAVX && (eltBitWidth == 32)) || (subtarget.HasAVX2 &&
				(eltBitWidth == 64)) || subtarget.HasXOP);
			if (canShiftBlend && dag.IsKnownToBeAPowerOfTwo(mask))
			{
				// Create a left-shift constant to get the mask bits over to the sign-bit.
				// vsel ((X & C) == 0), LHS, RHS --> vsel ((shl X, C') < 0), RHS, LHS
				let shlAmt = dag.FoldConstantArithmetic(ISD.CTLZ, loc, mskVT, SDValue[?](mask));
				if (shlAmt.IsValid)
				{
					let shl = dag.GetNode(ISD.SHL, loc, mskVT, and[0], shlAmt);
					let newCond = dag.GetSetCC(loc, condVT, shl, cond[1], CondCode.SETLT);
					return dag.GetSelect(loc, type, newCond, rhs, lhs);
				}
			}
		}
		return default;
	}

	/// Combine:
	///   (brcond/cmov/setcc .., (cmp (atomic_load_add x, 1), 0), COND_S)
	/// to:
	///   (brcond/cmov/setcc .., (LADD x, 1), COND_LE)
	/// i.e., reusing the EFLAGS produced by the LOCKed instruction.
	/// Note that this is only legal for some op/cc combinations.
	static SDValue CombineSetCCAtomicArith(SDValue cmp, ref int cc, SelectionDAG dag, X86Subtarget subtarget)
	{
		// This combine only operates on CMP-like nodes.
		if (!((cmp.Opcode == X86ISD.CMP) || ((cmp.Opcode == X86ISD.SUB) && !cmp.mNode.HasAnyUseOfValue(0))))
			return default;
		// Can't replace the cmp if it has more uses than the one we're looking at.
		// FIXME: We would like to be able to handle this, but would need to make sure
		// all uses were updated.
		if (!cmp.HasOneUse)
			return default;
		// This only applies to variations of the common case:
		//   (icmp slt x, 0) -> (icmp sle (add x, 1), 0)
		//   (icmp sge x, 0) -> (icmp sgt (add x, 1), 0)
		//   (icmp sle x, 0) -> (icmp slt (sub x, 1), 0)
		//   (icmp sgt x, 0) -> (icmp sge (sub x, 1), 0)
		// Using the proper condcodes (see below), overflow is checked for.
		// FIXME: We can generalize both constraints:
		// - XOR/OR/AND (if they were made to survive AtomicExpand)
		// - LHS != 1
		// if the result is compared.
		let cmpLHS = cmp[0];
		var cmpRHS = cmp[1];
		let cmpVT = cmpLHS.Type;
		if (!cmpLHS.HasOneUse)
			return default;
		int32 opc = cmpLHS.Opcode;
		if ((opc != ISD.ATOMIC_LOAD_ADD) && (opc != ISD.ATOMIC_LOAD_SUB))
			return default;
		var opRHS = cmpLHS[2];
		let opRHSC = opRHS.mNode as ConstantSDNode;
		if (opRHSC == null)
			return default;
		var addend = opRHSC.APIntValue;
		if (opc == ISD.ATOMIC_LOAD_SUB)
			addend = -addend;
		let cmpRHSC = cmpRHS.mNode as ConstantSDNode;
		if (cmpRHSC == null)
			return default;
		var comparison = cmpRHSC.APIntValue;
		let negAddend = -addend;
		// See if we can adjust the CC to make the comparison match the negated
		// addend.
		if (comparison != negAddend)
		{
			let incComparison = comparison + 1;
			if (incComparison == negAddend)
			{
				if ((cc == X86.COND_A) && !comparison.IsAllOnes)
				{
					comparison = incComparison;
					cc = X86.COND_AE;
				}
				else if ((cc == X86.COND_LE) && !comparison.IsSignedMax)
				{
					comparison = incComparison;
					cc = X86.COND_L;
				}
			}
			let decComparison = comparison - 1;
			if (decComparison == negAddend)
			{
				if ((cc == X86.COND_AE) && !comparison.IsZero)
				{
					comparison = decComparison;
					cc = X86.COND_A;
				}
				else if ((cc == X86.COND_L) && !comparison.IsSignedMin)
				{
					comparison = decComparison;
					cc = X86.COND_LE;
				}
			}
		}
		// If the addend is the negation of the comparison value, then we can do
		// a full comparison by emitting the atomic arithmetic as a locked sub.
		if (comparison == negAddend)
		{
			// The CC is fine, but we need to rewrite the LHS of the comparison as an
			// atomic sub.
			let an = (AtomicSDNode)cmpLHS.mNode;
			let atomicSub = dag.GetAtomic(ISD.ATOMIC_LOAD_SUB, cmpLHS, cmpVT, cmpLHS[0], cmpLHS[1], dag.GetConstant(negAddend, cmpRHS, cmpVT), an.mMMO);
			let lockOp = LowerAtomicArithWithLOCK(atomicSub, dag, subtarget);
			dag.ReplaceAllUsesOfValueWith(cmpLHS.GetValue(0), dag.GetUndef(cmpVT));
			dag.ReplaceAllUsesOfValueWith(cmpLHS.GetValue(1), lockOp.GetValue(1));
			return lockOp;
		}
		// We can handle comparisons with zero in a number of cases by manipulating
		// the CC used.
		if (!comparison.IsZero)
			return default;
		if ((cc == X86.COND_S) && (addend == 1))
			cc = X86.COND_LE;
		else if ((cc == X86.COND_NS) && (addend == 1))
			cc = X86.COND_G;
		else if ((cc == X86.COND_G) && (addend == ((uint64)-1)))
			cc = X86.COND_GE;
		else if ((cc == X86.COND_LE) && (addend == ((uint64)-1)))
			cc = X86.COND_L;
		else
			return default;
		let lockOp = LowerAtomicArithWithLOCK(cmpLHS, dag, subtarget);
		dag.ReplaceAllUsesOfValueWith(cmpLHS.GetValue(0), dag.GetUndef(cmpVT));
		dag.ReplaceAllUsesOfValueWith(cmpLHS.GetValue(1), lockOp.GetValue(1));
		return lockOp;
	}
}
