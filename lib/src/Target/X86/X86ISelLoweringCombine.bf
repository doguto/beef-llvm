// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (PerformDAGCombine)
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
	static SDValue CombinePMULDQ(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		var lhs = n[0];
		var rhs = n[1];
		// Canonicalize constant to RHS.
		if (dag.IsConstantIntBuildVectorOrConstantInt(lhs) && !dag.IsConstantIntBuildVectorOrConstantInt(rhs))
			return dag.GetNode(n.mOpcode, n, n.GetType(0), rhs, lhs);
		// Multiply by zero.
		// Don't return RHS as it may contain UNDEFs.
		if (SDPattern.IsBuildVectorAllZeros(rhs.mNode))
			return dag.GetConstant(0, n, n.GetType(0));
		// PMULDQ/PMULUDQ only uses lower 32 bits from each vector element.
		let tli = dag.mTLI;
		if (tli.SimplifyDemandedBits(SDValue(n, 0), APInt.AllOnes(64), dci))
			return SDValue(n, 0);
		// If the input is an extend_invec and the SimplifyDemandedBits call didn't
		// convert it to any_extend_invec, due to the LegalOperations check, do the
		// conversion directly to a vector shuffle manually. This exposes combine
		// opportunities missed by combineEXTEND_VECTOR_INREG not calling
		// combineX86ShufflesRecursively on SSE4.1 targets.
		// FIXME: This is basically a hack around several other issues related to
		// ANY_EXTEND_VECTOR_INREG.
		if ((n.GetType(0) == MVT.v2i64) && lhs.HasOneUse && ((lhs.Opcode == ISD.ZERO_EXTEND_VECTOR_INREG) || (lhs.Opcode == ISD.SIGN_EXTEND_VECTOR_INREG)) &&
			(lhs[0].Type == MVT.v4i32))
		{
			SDLoc loc = n;
			lhs = dag.GetVectorShuffle(MVT.v4i32, loc, lhs[0], lhs[0], int32[?](0, -1, 1, -1));
			lhs = dag.GetBitcast(MVT.v2i64, lhs);
			return dag.GetNode(n.mOpcode, loc, MVT.v2i64, lhs, rhs);
		}
		if ((n.GetType(0) == MVT.v2i64) && rhs.HasOneUse && ((rhs.Opcode == ISD.ZERO_EXTEND_VECTOR_INREG) || (rhs.Opcode == ISD.SIGN_EXTEND_VECTOR_INREG)) &&
			(rhs[0].Type == MVT.v4i32))
		{
			SDLoc loc = n;
			rhs = dag.GetVectorShuffle(MVT.v4i32, loc, rhs[0], rhs[0], int32[?](0, -1, 1, -1));
			rhs = dag.GetBitcast(MVT.v2i64, rhs);
			return dag.GetNode(n.mOpcode, loc, MVT.v2i64, lhs, rhs);
		}
		return default;
	}

	/// Simplify VPMADDUBSW/VPMADDWD operations.
	static SDValue CombineVPMADD(SDNode n, SelectionDAG dag, DAGCombinerInfo dci)
	{
		let type = n.GetSimpleType(0);
		let lhs = n[0];
		let rhs = n[1];
		int32 opc = n.mOpcode;
		let isPMADDWD = opc == X86ISD.VPMADDWD;
		// Multiply by zero.
		// Don't return LHS/RHS as it may contain UNDEFs.
		if (SDPattern.IsBuildVectorAllZeros(lhs.mNode) || SDPattern.IsBuildVectorAllZeros(rhs.mNode))
			return dag.GetConstant(0, n, type);
		// Constant folding.
		APInt lhsUndefs = default;
		APInt rhsUndefs = default;
		let lhsBits = scope List<APInt>();
		let rhsBits = scope List<APInt>();
		int srcEltBits = lhs.ScalarBits;
		int dstEltBits = type.ScalarBits;
		if (GetTargetConstantBitsFromNode(lhs, srcEltBits, ref lhsUndefs, lhsBits) && GetTargetConstantBitsFromNode(rhs, srcEltBits, ref rhsUndefs, rhsBits))
		{
			let result = scope List<APInt>();
			let e = lhsBits.Count;
			for (int i = 0; i != e; i += 2)
			{
				var lhsLo = lhsBits[i + 0];
				var lhsHi = lhsBits[i + 1];
				let rhsLo = rhsBits[i + 0];
				let rhsHi = rhsBits[i + 1];
				lhsLo = isPMADDWD ? lhsLo.SExt(dstEltBits) : lhsLo.ZExt(dstEltBits);
				lhsHi = isPMADDWD ? lhsHi.SExt(dstEltBits) : lhsHi.ZExt(dstEltBits);
				let lo = lhsLo * rhsLo.SExt(dstEltBits);
				let hi = lhsHi * rhsHi.SExt(dstEltBits);
				let res = isPMADDWD ? (lo + hi) : lo.SAddSat(hi);
				result.Add(res);
			}
			return GetConstVector(result, type, dag, n);
		}
		let tli = dag.mTLI;
		let demandedElts = APInt.AllOnes(type.Count);
		if (tli.SimplifyDemandedVectorElts(SDValue(n, 0), demandedElts, dci))
			return SDValue(n, 0);
		return default;
	}

	/// Simplify VPMADD52L/VPMADD52H operations.
	static SDValue CombineVPMADD52LH(SDNode n, SelectionDAG dag, DAGCombinerInfo dci)
	{
		let type = n.GetSimpleType(0);
		let addLow = n.mOpcode == X86ISD.VPMADD52L;
		let op0 = n[0];
		let op1 = n[1];
		let op2 = n[2];
		SDLoc loc = n;
		APInt c0 = default;
		APInt c1 = default;
		let hasC0 = IsConstantSplat(op0, ref c0);
		let hasC1 = IsConstantSplat(op1, ref c1);
		// lo/hi(C * X) + Z --> lo/hi(X * C) + Z
		if (hasC0 && !hasC1)
			return dag.GetNode(n.mOpcode, loc, type, op1, op0, op2);
		// lo(X * 1) + Z --> lo(X) + Z iff X == lo(X)
		if (addLow && hasC1 && c1.Trunc(52).IsOne)
		{
			let knownOp0 = dag.ComputeKnownBits(op0);
			if (knownOp0.CountMinLeadingZeros >= 12)
				return dag.GetNode(ISD.ADD, loc, type, op0, op2);
		}
		let tli = dag.mTLI;
		int numEltBits = type.ScalarBits;
		if (tli.SimplifyDemandedBits(SDValue(n, 0), APInt.AllOnes(numEltBits), dci))
			return SDValue(n, 0);
		return default;
	}

	static SDValue CombineEXTENDVECTORINREG(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let type = n.GetType(0);
		var inValue = n[0];
		int32 opcode = n.mOpcode;
		int32 inOpcode = inValue.Opcode;
		let tli = dag.mTLI;
		SDLoc loc = n;
		// Try to merge vector loads and extend_inreg to an extload.
		if (!dci.IsBeforeLegalizeOps && SDPattern.IsNormalLoad(inValue.mNode) && inValue.HasOneUse)
		{
			let ld = (LoadSDNode)inValue.mNode;
			if (ld.IsSimple)
			{
				let svt = inValue.SimpleType.Scalar;
				let ext = (opcode == ISD.SIGN_EXTEND_VECTOR_INREG) ? LoadExtType.SExtLoad : LoadExtType.ZExtLoad;
				let memVT = type.ChangeVectorElementType(svt);
				if (tli.IsLoadExtLegal(ext, type, memVT))
				{
					let load = dag.GetExtLoad(ext, loc, type, ld.Chain, ld.BasePtr, ld.PointerInfo, memVT, ld.BaseAlign, ld.mMMO.mFlags);
					dag.ReplaceAllUsesOfValueWith(SDValue(ld, 1), load.GetValue(1));
					return load;
				}
			}
		}
		// Fold EXTEND_VECTOR_INREG(EXTEND_VECTOR_INREG(X)) -> EXTEND_VECTOR_INREG(X).
		if (opcode == inOpcode)
			return dag.GetNode(opcode, loc, type, inValue[0]);
		// Fold EXTEND_VECTOR_INREG(EXTRACT_SUBVECTOR(EXTEND(X),0))
		// -> EXTEND_VECTOR_INREG(X).
		// TODO: Handle non-zero subvector indices.
		if ((inOpcode == ISD.EXTRACT_SUBVECTOR) && (inValue.GetConstantOperand(1) == 0) && (inValue[0].Opcode == SelectionDAG.GetOpcodeExtend(opcode)) &&
			(inValue[0][0].Bits == inValue.Bits))
			return dag.GetNode(opcode, loc, type, inValue[0][0]);
		// Fold EXTEND_VECTOR_INREG(BUILD_VECTOR(X,Y,?,?)) -> BUILD_VECTOR(X,0,Y,0).
		// TODO: Move to DAGCombine?
		if (!dci.IsBeforeLegalizeOps && (opcode == ISD.ZERO_EXTEND_VECTOR_INREG) && (inValue.Opcode == ISD.BUILD_VECTOR) && inValue.HasOneUse &&
			(inValue.Bits == type.Bits))
		{
			let numElts = type.Count;
			int scale = type.ScalarBits / inValue.ScalarBits;
			let eltVT = inValue[0].Type;
			let elts = scope List<SDValue>()..Resize(scale * numElts, dag.GetConstant(0, loc, eltVT));
			for (int i = 0; i != numElts; ++i)
				elts[i * scale] = inValue[i];
			return dag.GetBitcast(type, dag.GetBuildVector(inValue.Type, loc, elts));
		}
		// Attempt to combine as a shuffle on SSE41+ targets.
		if (subtarget.HasSSE41)
		{
			let op = SDValue(n, 0);
			if (tli.IsTypeLegal(type) && tli.IsTypeLegal(inValue.Type))
			{
				let res = CombineX86ShufflesRecursively(op, dag, subtarget);
				if (res.IsValid)
					return res;
			}
		}
		return default;
	}

	static SDValue CombineKSHIFT(SDNode n, SelectionDAG dag, DAGCombinerInfo dci)
	{
		let type = n.GetType(0);
		let tli = dag.mTLI;
		if (SDPattern.IsBuildVectorAllZeros(n[0].mNode))
			return dag.GetConstant(0, n, type);
		// Fold kshiftr(extract_subvector(X,C1),C2)
		//  --> extract_subvector(kshiftr(X,C1+C2),0)
		// Fold kshiftr(kshiftr(X,C1),C2) --> kshiftr(X,C1+C2)
		if (n.mOpcode == X86ISD.KSHIFTR)
		{
			SDLoc loc = n;
			if ((n[0].Opcode == ISD.EXTRACT_SUBVECTOR) || (n[0].Opcode == X86ISD.KSHIFTR))
			{
				let src = n[0][0];
				uint64 amt = n.GetConstantOperand(1) + n[0].GetConstantOperand(1);
				let srcVT = src.Type;
				if (tli.IsTypeLegal(srcVT) && (amt < (uint64)srcVT.Count))
				{
					let shift = dag.GetNode(X86ISD.KSHIFTR, loc, srcVT, src, dag.GetTargetConstant(amt, loc, MVT.i8));
					return dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, shift, dag.GetVectorIdxConstant(0, loc));
				}
			}
		}
		let demandedElts = APInt.AllOnes(type.Count);
		if (tli.SimplifyDemandedVectorElts(SDValue(n, 0), demandedElts, dci))
			return SDValue(n, 0);
		return default;
	}

	/// Optimize (fp16_to_fp (fp_to_fp16 X)) to VCVTPS2PH followed by VCVTPH2PS.
	/// Done as a combine because the lowering for fp16_to_fp and fp_to_fp16 produce
	/// extra instructions between the conversion due to going to scalar and back.
	static SDValue CombineFP16TOFP(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		if (subtarget.UseSoftFloat || !subtarget.HasF16C)
			return default;
		if (n[0].Opcode != ISD.FP_TO_FP16)
			return default;
		if ((n.GetType(0) != MVT.f32) || (n[0][0].Type != MVT.f32))
			return default;
		SDLoc loc = n;
		var res = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v4f32, n[0][0]);
		res = dag.GetNode(X86ISD.CVTPS2PH, loc, MVT.v8i16, res, dag.GetTargetConstant(4, loc, MVT.i32));
		res = dag.GetNode(X86ISD.CVTPH2PS, loc, MVT.v4f32, res);
		return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, MVT.f32, res, dag.GetVectorIdxConstant(0, loc));
	}

	static SDValue CombineFPEXTEND(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let type = n.GetType(0);
		let isStrict = n.IsStrictFPOpcode;
		var src = n[isStrict ? 1 : 0];
		let srcVT = src.Type;
		SDLoc loc = n;
		if (srcVT.Scalar == MVT.bf16)
		{
			if (dci.IsAfterLegalizeDAG && (src.Opcode == ISD.FP_ROUND) && !isStrict && (src[0].Type == type))
				return src[0];
			if (!srcVT.IsVector)
				return default;
			if (type.Scalar == MVT.f64)
			{
				let tmpVT = type.ChangeVectorElementType(MVT.f32);
				return dag.GetNode(ISD.FP_EXTEND, loc, type, dag.GetNode(ISD.FP_EXTEND, loc, tmpVT, src));
			}
			let nvt = srcVT.ChangeVectorElementType(MVT.i32);
			src = dag.GetBitcast(srcVT.ChangeTypeToInteger(), src);
			src = dag.GetNode(ISD.ZERO_EXTEND, loc, nvt, src);
			src = dag.GetNode(ISD.SHL, loc, nvt, src, dag.GetConstant(16, loc, nvt));
			return dag.GetBitcast(type, src);
		}
		if (!subtarget.HasF16C || subtarget.UseSoftFloat)
			return default;
		if (subtarget.HasFP16)
			return default;
		if (!srcVT.IsVector || (srcVT.Scalar != MVT.f16))
			return default;
		if ((type.Scalar != MVT.f32) && (type.Scalar != MVT.f64))
			return default;
		let numElts = type.Count;
		if ((numElts == 1) || !MathExtras.IsPowerOf2((uint32)numElts))
			return default;
		// Convert the input to vXi16.
		let intVT = srcVT.ChangeVectorElementTypeToInteger();
		src = dag.GetBitcast(intVT, src);
		// Widen to at least 8 input elements.
		if (numElts < 8)
		{
			int numConcats = 8 / numElts;
			let fill = (numElts == 4) ? dag.GetUndef(intVT) : dag.GetConstant(0, loc, intVT);
			let ops = scope List<SDValue>()..Resize(numConcats, fill);
			ops[0] = src;
			src = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v8i16, ops);
		}
		// Destination is vXf32 with at least 4 elements.
		let cvtVT = EVT.Vector(MVT.f32, Math.Max(4, numElts));
		SDValue cvt = default;
		SDValue chain = default;
		if (isStrict)
		{
			cvt = dag.GetNode(X86ISD.STRICT_CVTPH2PS, loc, EVT[?](cvtVT, MVT.Other), SDValue[?](n[0], src));
			chain = cvt.GetValue(1);
		}
		else
			cvt = dag.GetNode(X86ISD.CVTPH2PS, loc, cvtVT, src);
		if (numElts < 4)
			cvt = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, MVT.v2f32, cvt, dag.GetVectorIdxConstant(0, loc));
		if (isStrict)
		{
			// Extend to the original VT if necessary.
			if (cvt.Type != type)
			{
				cvt = dag.GetNode(ISD.STRICT_FP_EXTEND, loc, EVT[?](type, MVT.Other), SDValue[?](chain, cvt));
				chain = cvt.GetValue(1);
			}
			return dag.GetMergeValues(SDValue[?](cvt, chain), loc);
		}
		// Extend to the original VT if necessary.
		return dag.GetNode(ISD.FP_EXTEND, loc, type, cvt);
	}

	/// Try to find a larger VBROADCAST_LOAD/SUBV_BROADCAST_LOAD that we can extract.
	static SDValue CombineBROADCASTLOAD(SDNode n, SelectionDAG dag, DAGCombinerInfo dci)
	{
		let memIntrin = (MemIntrinsicSDNode)n;
		let ptr = memIntrin.BasePtr;
		let chain = memIntrin.Chain;
		let type = n.GetSimpleType(0);
		let memVT = memIntrin.mMemoryVT;
		// Look at other users of our base pointer and try to find a wider broadcast.
		// The input chain and the size of the memory VT must match.
		for (let user in ptr.mNode.Users)
		{
			if ((user != n) && (user.mOpcode == n.mOpcode) && (((MemIntrinsicSDNode)user).BasePtr == ptr) && (((MemIntrinsicSDNode)user).Chain == chain) &&
				(((MemIntrinsicSDNode)user).mMemoryVT.Bits == memVT.Bits) && (user.GetType(0).Bits > type.Bits))
			{
				dag.MakeEquivalentMemoryOrdering(SDValue(n, 1), SDValue(user, 1));
				var extract = ExtractSubVector(SDValue(user, 0), 0, dag, n, type.Bits);
				extract = dag.GetBitcast(type, extract);
				extract = dci.CombineTo(n, extract, SDValue(user, 1));
				return extract;
			}
		}
		return default;
	}

	static SDValue CombineFPROUND(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		if (!subtarget.HasF16C || subtarget.UseSoftFloat)
			return default;
		let isStrict = n.IsStrictFPOpcode;
		let type = n.GetType(0);
		var src = n[isStrict ? 1 : 0];
		let srcVT = src.Type;
		if (!type.IsVector || (type.Scalar != MVT.f16) || (srcVT.Scalar != MVT.f32))
			return default;
		SDLoc loc = n;
		SDValue cvt = default;
		SDValue chain = default;
		let numElts = type.Count;
		if (subtarget.HasFP16)
		{
			// Combine (v8f16 fp_round(concat_vectors(v4f32 (xint_to_fp v4i64),
			//                                        v4f32 (xint_to_fp v4i64))))
			// into (v8f16 vector_shuffle(v8f16 (CVTXI2P v4i64),
			//                            v8f16 (CVTXI2P v4i64)))
			if ((numElts == 8) && (src.Opcode == ISD.CONCAT_VECTORS) && (src.NumOperands == 2))
			{
				SDValue cvt0 = default;
				SDValue cvt1 = default;
				let op0 = src[0];
				let op1 = src[1];
				let isOp0Strict = op0.mNode.IsStrictFPOpcode;
				if ((op0.Opcode != op1.Opcode) || ((op0[isOp0Strict ? 1 : 0]).Type != MVT.v4i64) || ((op1[isOp0Strict ? 1 : 0]).Type != MVT.v4i64))
					return default;
				int32[?] mask = .(0, 1, 2, 3, 8, 9, 10, 11);
				if (isStrict)
				{
					int32 opc = (op0.Opcode == ISD.STRICT_SINT_TO_FP) ? X86ISD.STRICT_CVTSI2P : X86ISD.STRICT_CVTUI2P;
					cvt0 = dag.GetNode(opc, loc, EVT[?](MVT.v8f16, MVT.Other), SDValue[?](op0[0], op0[1]));
					cvt1 = dag.GetNode(opc, loc, EVT[?](MVT.v8f16, MVT.Other), SDValue[?](op1[0], op1[1]));
					cvt = dag.GetVectorShuffle(MVT.v8f16, loc, cvt0, cvt1, mask);
					return dag.GetMergeValues(SDValue[?](cvt, cvt0.GetValue(1)), loc);
				}
				int32 opc = (op0.Opcode == ISD.SINT_TO_FP) ? X86ISD.CVTSI2P : X86ISD.CVTUI2P;
				cvt0 = dag.GetNode(opc, loc, MVT.v8f16, op0[0]);
				cvt1 = dag.GetNode(opc, loc, MVT.v8f16, op1[0]);
				return cvt = dag.GetVectorShuffle(MVT.v8f16, loc, cvt0, cvt1, mask);
			}
			return default;
		}
		if ((numElts == 1) || !MathExtras.IsPowerOf2((uint32)numElts))
			return default;
		// Widen to at least 4 input elements.
		if (numElts < 4)
			src = dag.GetNode(ISD.CONCAT_VECTORS, loc, MVT.v4f32, src, dag.GetConstantFP(0.0, loc, srcVT));
		// Destination is v8i16 with at least 8 elements.
		let cvtVT = EVT.Vector(MVT.i16, Math.Max(8, numElts));
		let rnd = dag.GetTargetConstant(4, loc, MVT.i32);
		if (isStrict)
		{
			cvt = dag.GetNode(X86ISD.STRICT_CVTPS2PH, loc, EVT[?](cvtVT, MVT.Other), SDValue[?](n[0], src, rnd));
			chain = cvt.GetValue(1);
		}
		else
			cvt = dag.GetNode(X86ISD.CVTPS2PH, loc, cvtVT, src, rnd);
		// Extract down to real number of elements.
		if (numElts < 8)
		{
			let intVT = type.ChangeVectorElementTypeToInteger();
			cvt = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, intVT, cvt, dag.GetVectorIdxConstant(0, loc));
		}
		cvt = dag.GetBitcast(type, cvt);
		if (isStrict)
			return dag.GetMergeValues(SDValue[?](cvt, chain), loc);
		return cvt;
	}

	static SDValue CombineMOVDQ2Q(SDNode n, SelectionDAG dag)
	{
		let src = n[0];
		// Turn MOVDQ2Q+simple_load into an mmx load.
		if (SDPattern.IsNormalLoad(src.mNode) && src.HasOneUse)
		{
			let ln = (LoadSDNode)src.mNode;
			if (ln.IsSimple)
			{
				let newLd = dag.GetLoad(MVT.x86mmx, n, ln.Chain, ln.BasePtr, ln.PointerInfo, ln.BaseAlign, ln.mMMO.mFlags);
				dag.ReplaceAllUsesOfValueWith(SDValue(ln, 1), newLd.GetValue(1));
				return newLd;
			}
		}
		return default;
	}

	static SDValue CombinePDEP(SDNode n, SelectionDAG dag, DAGCombinerInfo dci)
	{
		int numBits = n.GetSimpleType(0).Bits;
		let tli = dag.mTLI;
		if (tli.SimplifyDemandedBits(SDValue(n, 0), APInt.AllOnes(numBits), dci))
			return SDValue(n, 0);
		return default;
	}

	/// Fixup the MMX intrinsics' types: in IR they are expressed with <1 x i64>,
	/// and so SelectionDAGBuilder creates them with v1i64 types, but they need to
	/// use x86mmx instead.
	static SDValue FixupMMXIntrinsicTypes(SDNode n, SelectionDAG dag)
	{
		SDLoc loc = n;
		var madeChange = false;
		var castReturnVal = false;
		let args = scope List<SDValue>();
		for (let arg in n.Operands)
		{
			if (arg.Type == MVT.v1i64)
			{
				madeChange = true;
				args.Add(dag.GetBitcast(MVT.x86mmx, arg));
			}
			else
				args.Add(arg);
		}
		let vts = n.mTypes;
		var newVTs = vts;
		if ((vts.mCount > 0) && (vts.mTypes[0] == MVT.v1i64))
		{
			let newVTArr = scope List<EVT>(Span<EVT>(vts.mTypes, vts.mCount));
			newVTArr[0] = MVT.x86mmx;
			newVTs = dag.GetVTList(newVTArr);
			madeChange = true;
			castReturnVal = true;
		}
		if (madeChange)
		{
			let result = dag.GetNode(n.mOpcode, loc, newVTs, args);
			if (castReturnVal)
			{
				let returns = scope List<SDValue>();
				let e = result.mNode.NumValues;
				for (int i = 0; i != e; ++i)
					returns.Add(result.GetValue(i));
				returns[0] = dag.GetBitcast(MVT.v1i64, returns[0]);
				return dag.GetMergeValues(returns, loc);
			}
			return result;
		}
		return default;
	}

	static SDValue CombineINTRINSICWOCHAIN(SDNode n, SelectionDAG dag, DAGCombinerInfo dci)
	{
		if (!dci.IsBeforeLegalize)
			return default;
				let intrData = X86IntrinsicData.GetWithoutChain(IntrinsicName(n, 0));
		if ((intrData != null) && (intrData.mType == X86IntrinsicType.INTR_TYPE_CAST_MMX))
			return FixupMMXIntrinsicTypes(n, dag);
		return default;
	}

	static SDValue CombineINTRINSICWCHAIN(SDNode n, SelectionDAG dag, DAGCombinerInfo dci)
	{
		if (!dci.IsBeforeLegalize)
			return default;
				let intrData = X86IntrinsicData.GetWithChain(IntrinsicName(n, 1));
		if ((intrData != null) && (intrData.mType == X86IntrinsicType.INTR_TYPE_CAST_MMX))
			return FixupMMXIntrinsicTypes(n, dag);
		return default;
	}

	static SDValue CombineINTRINSICVOID(SDNode n, SelectionDAG dag, DAGCombinerInfo dci)
	{
		if (!dci.IsBeforeLegalize)
			return default;
				let intrData = X86IntrinsicData.GetWithChain(IntrinsicName(n, 1));
		if ((intrData != null) && (intrData.mType == X86IntrinsicType.INTR_TYPE_CAST_MMX))
			return FixupMMXIntrinsicTypes(n, dag);
		return default;
	}

	public override SDValue PerformDAGCombine(SDNode n, DAGCombinerInfo dci)
	{
		let dag = dci.mDAG;
		switch (n.mOpcode)
		{
		case ISD.SCALAR_TO_VECTOR:
			return CombineSCALARTOVECTOR(n, dag, mSubtarget);
		case ISD.EXTRACT_VECTOR_ELT, X86ISD.PEXTRW, X86ISD.PEXTRB:
			return CombineExtractVectorElt(n, dag, dci, mSubtarget);
		case ISD.CONCAT_VECTORS:
			return CombineCONCATVECTORS(n, dag, dci, mSubtarget);
		case ISD.INSERT_SUBVECTOR:
			return CombineINSERTSUBVECTOR(n, dag, dci, mSubtarget);
		case ISD.EXTRACT_SUBVECTOR:
			return CombineEXTRACTSUBVECTOR(n, dag, dci, mSubtarget);
		case ISD.VSELECT, ISD.SELECT, X86ISD.BLENDV:
			return CombineSelect(n, dag, dci, mSubtarget);
		case ISD.BITCAST:
			return CombineBitcast(n, dag, dci, mSubtarget);
		case X86ISD.CMOV:
			return CombineCMov(n, dag, dci, mSubtarget);
		case X86ISD.CMP:
			return CombineCMP(n, dag, dci, mSubtarget);
		case ISD.ADD:
			return CombineAdd(n, dag, dci, mSubtarget);
		case ISD.SUB:
			return CombineSub(n, dag, dci, mSubtarget);
		case X86ISD.ADD, X86ISD.SUB:
			return CombineX86AddSub(n, dag, dci, mSubtarget);
		case ISD.SADDSAT, ISD.SSUBSAT:
			return CombineToHorizontalAddSub(n, dag, mSubtarget);
		case X86ISD.CLOAD, X86ISD.CSTORE:
			return CombineX86CloadCstore(n, dag);
		case X86ISD.SBB:
			return CombineSBB(n, dag);
		case X86ISD.ADC:
			return CombineADC(n, dag, dci);
		case ISD.MUL:
			return CombineMul(n, dag, dci, mSubtarget);
		case ISD.SHL:
			return CombineShiftLeft(n, dag, mSubtarget);
		case ISD.SRA:
			return CombineShiftRightArithmetic(n, dag, mSubtarget);
		case ISD.SRL:
			return CombineShiftRightLogical(n, dag, dci, mSubtarget);
		case ISD.AND:
			return CombineAnd(n, dag, dci, mSubtarget);
		case ISD.OR:
			return CombineOr(n, dag, dci, mSubtarget);
		case ISD.XOR:
			return CombineXor(n, dag, dci, mSubtarget);
		case ISD.BITREVERSE:
			return CombineBITREVERSE(n, dag, dci, mSubtarget);
		case ISD.AVGCEILS, ISD.AVGCEILU, ISD.AVGFLOORS, ISD.AVGFLOORU:
			return CombineAVG(n, dag, dci, mSubtarget);
		case X86ISD.BEXTR, X86ISD.BEXTRI:
			return CombineBEXTR(n, dag, dci, mSubtarget);
		case ISD.LOAD:
			return CombineLoad(n, dag, dci, mSubtarget);
		case ISD.MLOAD:
			return CombineMaskedLoad(n, dag, dci, mSubtarget);
		case ISD.STORE:
			return CombineStore(n, dag, dci, mSubtarget);
		case ISD.MSTORE:
			return CombineMaskedStore(n, dag, dci, mSubtarget);
		case X86ISD.VEXTRACT_STORE:
			return CombineVEXTRACTSTORE(n, dag, dci, mSubtarget);
		case ISD.SINT_TO_FP, ISD.STRICT_SINT_TO_FP:
			return CombineSIntToFP(n, dag, dci, mSubtarget);
		case ISD.UINT_TO_FP, ISD.STRICT_UINT_TO_FP:
			return CombineUIntToFP(n, dag, mSubtarget);
		case ISD.FP_TO_SINT:
			return CombineFPToSInt(n, dag, mSubtarget);
		case ISD.LRINT, ISD.LLRINT:
			return CombineLRINTLLRINT(n, dag, mSubtarget);
		case ISD.FADD, ISD.FSUB:
			return CombineFaddFsub(n, dag, mSubtarget);
		case X86ISD.VFCMULC, X86ISD.VFMULC:
			return CombineFMulcFCMulc(n, dag, mSubtarget);
		case ISD.FNEG:
			return CombineFneg(n, dag, dci, mSubtarget);
		case ISD.TRUNCATE:
			return CombineTruncate(n, dag, mSubtarget);
		case X86ISD.VTRUNC:
			return CombineVTRUNC(n, dag, dci);
		case X86ISD.ANDNP:
			return CombineAndnp(n, dag, dci, mSubtarget);
		case X86ISD.FAND:
			return CombineFAnd(n, dag, mSubtarget);
		case X86ISD.FANDN:
			return CombineFAndn(n, dag, mSubtarget);
		case X86ISD.FXOR, X86ISD.FOR:
			return CombineFOr(n, dag, dci, mSubtarget);
		case X86ISD.FMIN, X86ISD.FMAX:
			return CombineFMinFMax(n, dag);
		case ISD.FMINNUM, ISD.FMAXNUM:
			return CombineFMinNumFMaxNum(n, dag, mSubtarget);
		case X86ISD.CVTSI2P, X86ISD.CVTUI2P:
			return CombineX86INTTOFP(n, dag, dci);
		case X86ISD.CVTP2SI, X86ISD.CVTP2UI, X86ISD.STRICT_CVTTP2SI, X86ISD.CVTTP2SI, X86ISD.STRICT_CVTTP2UI, X86ISD.CVTTP2UI:
			return CombineCVTP2ICVTTP2I(n, dag, dci);
		case X86ISD.STRICT_CVTPH2PS, X86ISD.CVTPH2PS:
			return CombineCVTPH2PS(n, dag, dci);
		case X86ISD.BT:
			return CombineBT(n, dag, dci);
		case ISD.ANY_EXTEND, ISD.ZERO_EXTEND:
			return CombineZext(n, dag, dci, mSubtarget);
		case ISD.SIGN_EXTEND:
			return CombineSext(n, dag, dci, mSubtarget);
		case ISD.SIGN_EXTEND_INREG:
			return CombineSignExtendInReg(n, dag, mSubtarget);
		case ISD.ANY_EXTEND_VECTOR_INREG, ISD.SIGN_EXTEND_VECTOR_INREG, ISD.ZERO_EXTEND_VECTOR_INREG:
			return CombineEXTENDVECTORINREG(n, dag, dci, mSubtarget);
		case ISD.SETCC:
			return CombineSetCC(n, dag, dci, mSubtarget);
		case X86ISD.SETCC:
			return CombineX86SetCC(n, dag, mSubtarget);
		case X86ISD.BRCOND:
			return CombineBrCond(n, dag, mSubtarget);
		case X86ISD.PACKSS, X86ISD.PACKUS:
			return CombineVectorPack(n, dag, dci, mSubtarget);
		case X86ISD.HADD, X86ISD.HSUB, X86ISD.FHADD, X86ISD.FHSUB:
			return CombineVectorHADDSUB(n, dag, dci, mSubtarget);
		case X86ISD.VSHL, X86ISD.VSRA, X86ISD.VSRL:
			return CombineVectorShiftVar(n, dag, dci, mSubtarget);
		case X86ISD.VSHLI, X86ISD.VSRAI, X86ISD.VSRLI:
			return CombineVectorShiftImm(n, dag, dci, mSubtarget);
		case ISD.INSERT_VECTOR_ELT, X86ISD.PINSRB, X86ISD.PINSRW:
			return CombineVectorInsert(n, dag, dci, mSubtarget);
		case X86ISD.SHUFP, X86ISD.INSERTPS, X86ISD.EXTRQI, X86ISD.INSERTQI, X86ISD.VALIGN, X86ISD.PALIGNR, X86ISD.VSHLDQ, X86ISD.VSRLDQ, X86ISD.BLENDI,
			X86ISD.UNPCKH, X86ISD.UNPCKL, X86ISD.MOVHLPS, X86ISD.MOVLHPS, X86ISD.PSHUFB, X86ISD.PSHUFD, X86ISD.PSHUFHW, X86ISD.PSHUFLW, X86ISD.MOVSHDUP,
			X86ISD.MOVSLDUP, X86ISD.MOVDDUP, X86ISD.MOVSS, X86ISD.MOVSD, X86ISD.MOVSH, X86ISD.VBROADCAST, X86ISD.VPPERM, X86ISD.VPERMI, X86ISD.VPERMV,
			X86ISD.VPERMV3, X86ISD.VPERMIL2, X86ISD.VPERMILPI, X86ISD.VPERMILPV, X86ISD.VPERM2X128, X86ISD.SHUF128, X86ISD.VZEXT_MOVL, X86ISD.COMPRESS,
			X86ISD.EXPAND, ISD.VECTOR_SHUFFLE:
			return CombineShuffle(n, dag, dci, mSubtarget);
		case X86ISD.FMADD_RND, X86ISD.FMSUB, X86ISD.STRICT_FMSUB, X86ISD.FMSUB_RND, X86ISD.FNMADD, X86ISD.STRICT_FNMADD, X86ISD.FNMADD_RND, X86ISD.FNMSUB,
			X86ISD.STRICT_FNMSUB, X86ISD.FNMSUB_RND, ISD.FMA, ISD.STRICT_FMA:
			return CombineFMA(n, dag, dci, mSubtarget);
		case X86ISD.FMADDSUB_RND, X86ISD.FMSUBADD_RND, X86ISD.FMADDSUB, X86ISD.FMSUBADD:
			return CombineFMADDSUB(n, dag, dci);
		case X86ISD.MOVMSK:
			return CombineMOVMSK(n, dag, dci, mSubtarget);
		case X86ISD.TESTP:
			return CombineTESTP(n, dag, dci, mSubtarget);
		case X86ISD.MGATHER, X86ISD.MSCATTER:
			return CombineX86GatherScatter(n, dag, dci);
		case ISD.MGATHER, ISD.MSCATTER:
			return CombineGatherScatter(n, dag, dci);
		case X86ISD.PCMPEQ, X86ISD.PCMPGT:
			return CombineVectorCompare(n, dag, mSubtarget);
		case X86ISD.PMULDQ, X86ISD.PMULUDQ:
			return CombinePMULDQ(n, dag, dci, mSubtarget);
		case X86ISD.VPMADDUBSW, X86ISD.VPMADDWD:
			return CombineVPMADD(n, dag, dci);
		case X86ISD.VPMADD52L, X86ISD.VPMADD52H:
			return CombineVPMADD52LH(n, dag, dci);
		case X86ISD.KSHIFTL, X86ISD.KSHIFTR:
			return CombineKSHIFT(n, dag, dci);
		case ISD.FP16_TO_FP:
			return CombineFP16TOFP(n, dag, mSubtarget);
		case ISD.STRICT_FP_EXTEND, ISD.FP_EXTEND:
			return CombineFPEXTEND(n, dag, dci, mSubtarget);
		case ISD.STRICT_FP_ROUND, ISD.FP_ROUND:
			return CombineFPROUND(n, dag, mSubtarget);
		case X86ISD.VBROADCAST_LOAD, X86ISD.SUBV_BROADCAST_LOAD:
			return CombineBROADCASTLOAD(n, dag, dci);
		case X86ISD.MOVDQ2Q:
			return CombineMOVDQ2Q(n, dag);
		case X86ISD.PDEP:
			return CombinePDEP(n, dag, dci);
		case ISD.INTRINSIC_WO_CHAIN:
			return CombineINTRINSICWOCHAIN(n, dag, dci);
		case ISD.INTRINSIC_W_CHAIN:
			return CombineINTRINSICWCHAIN(n, dag, dci);
		case ISD.INTRINSIC_VOID:
			return CombineINTRINSICVOID(n, dag, dci);
		case ISD.FP_TO_SINT_SAT, ISD.FP_TO_UINT_SAT:
			return CombineFPTOXINTSAT(n, dag, mSubtarget);
		case ISD.FSHL, ISD.FSHR:
			return CombineFunnelShift(n, dag, dci, mSubtarget);
		// clang-format off
		default:
			break;
		// clang-format on
		}
		return default;
	}
}
