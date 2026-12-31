// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.MC;
using BeefLLVM.Support;
using static BeefLLVM.CodeGen.SDPatternMatch;

namespace BeefLLVM.Target;

extension X86TargetLowering
{
	static SDValue LowerEXTRACTVECTORELTSSE4(SDValue op, SelectionDAG dag)
	{
		let type = op.SimpleType;
		let vec = op[0];
		let idx = op[1];
		SDLoc loc = op;
		if (!vec.SimpleType.Is128BitVector)
			return default;
		if (type.Bits == 8)
		{
			// If IdxVal is 0, it's cheaper to do a move instead of a pextrb, unless
			// we're going to zero extend the register or fold the store.
			if (SDPattern.IsNullConstant(idx) && !MayFoldIntoZeroExtend(op) && !MayFoldIntoStore(op))
				return dag.GetNode(ISD.TRUNCATE, loc, MVT.i8, dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, MVT.i32, dag.GetBitcast(MVT.v4i32, vec), idx));
			int idxVal = (int)idx.mNode.AsZExtValue;
			let extract = dag.GetNode(X86ISD.PEXTRB, loc, MVT.i32, vec, dag.GetTargetConstant((uint64)idxVal, loc, MVT.i8));
			return dag.GetNode(ISD.TRUNCATE, loc, type, extract);
		}
		if (type == MVT.f32)
		{
			// EXTRACTPS outputs to a GPR32 register which will require a movd to copy
			// the result back to FR32 register. It's only worth matching if the
			// result has a single use which is a store or a bitcast to i32.  And in
			// the case of a store, it's not worth it if the index is a constant 0,
			// because a MOVSSmr can be used instead, which is smaller and faster.
			if (!op.HasOneUse)
				return default;
			let user = op.mNode.FirstUser;
			if (((user.mOpcode != ISD.STORE) || SDPattern.IsNullConstant(idx)) && ((user.mOpcode != ISD.BITCAST) || (user.GetType(0) != MVT.i32)))
				return default;
			let extract = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, MVT.i32, dag.GetBitcast(MVT.v4i32, vec), idx);
			return dag.GetBitcast(MVT.f32, extract);
		}
		if ((type == MVT.i32) || (type == MVT.i64))
			return op;
		return default;
	}

	/// Extract one bit from mask vector, like v16i1 or v8i1.
	/// AVX-512 feature.
	static SDValue ExtractBitFromMaskVector(SDValue op, SelectionDAG dag, X86Subtarget subtarget)
	{
		var vec = op[0];
		SDLoc loc = vec;
		let vecVT = vec.SimpleType;
		var idx = op[1];
		let idxC = idx.mNode as ConstantSDNode;
		let eltVT = op.SimpleType;
		// variable index can't be handled in mask registers,
		// extend vector to VR512/128
		if (idxC == null)
		{
			let numElts = vecVT.Count;
			// Extending v8i1/v16i1 to 512-bit get better performance on KNL
			// than extending to 128/256bit.
			if (numElts == 1)
			{
				vec = WidenMaskVector(vec, false, subtarget, dag, loc);
				let intVT = MVT.Integer(vec.Type.Count);
				return dag.GetNode(ISD.TRUNCATE, loc, MVT.i8, dag.GetBitcast(intVT, vec));
			}
			let extEltVT = (numElts <= 8) ? MVT.Integer(128 / numElts) : MVT.i8;
			let extVecVT = MVT.Vector(extEltVT, numElts);
			let ext = dag.GetNode(ISD.SIGN_EXTEND, loc, extVecVT, vec);
			let elt = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, extEltVT, ext, idx);
			return dag.GetNode(ISD.TRUNCATE, loc, eltVT, elt);
		}
		int idxVal = (int)idxC.ZExtValue;
		if (idxVal == 0)
			return op;
		// Extend to natively supported kshift.
		vec = WidenMaskVector(vec, false, subtarget, dag, loc);
		// Use kshiftr instruction to move to the lower element.
		vec = dag.GetNode(X86ISD.KSHIFTR, loc, vec.SimpleType, vec, dag.GetTargetConstant((uint64)idxVal, loc, MVT.i8));
		return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, op.Type, vec, dag.GetVectorIdxConstant(0, loc));
	}

	/// Helper to find all the extracted elements from a vector.
	static APInt GetExtractedDemandedElts(SDNode n)
	{
		let type = n.GetSimpleType(0);
		let numElts = type.Count;
		var demandedElts = APInt.Zero(numElts);
		for (let user in n.Users)
		{
			switch (user.mOpcode)
			{
			case X86ISD.PEXTRB, X86ISD.PEXTRW, ISD.EXTRACT_VECTOR_ELT:
				if (!(user[1].mNode is ConstantSDNode))
				{
					demandedElts.SetAllBits();
					return demandedElts;
				}
				demandedElts.SetBit((int)user.GetConstantOperand(1));
			case ISD.BITCAST:
				if (!(user.GetType(0).IsSimple) || !(user.GetType(0).IsVector))
				{
					demandedElts.SetAllBits();
					return demandedElts;
				}
				let demandedSrcElts = GetExtractedDemandedElts(user);
				demandedElts |= APInt.ScaleBitMask(demandedSrcElts, numElts);
			default:
				demandedElts.SetAllBits();
				return demandedElts;
			}
		}
		return demandedElts;
	}

	public SDValue LowerEXTRACTVECTORELT(SDValue op, SelectionDAG dag)
	{
		SDLoc loc = op;
		var vec = op[0];
		let vecVT = vec.SimpleType;
		var idx = op[1];
		let idxC = idx.mNode as ConstantSDNode;
		if (vecVT.Scalar == MVT.i1)
			return ExtractBitFromMaskVector(op, dag, mSubtarget);
		if (idxC == null)
		{
			// Its more profitable to go through memory (1 cycles throughput)
			// than using VMOVD + VPERMV/PSHUFB sequence (2/3 cycles throughput)
			// IACA tool was used to get performance estimation
			// (https://software.intel.com/en-us/articles/intel-architecture-code-analyzer)
			// example : extractelement <16 x i8> %a, i32 %i
			// Block Throughput: 3.00 Cycles
			// Throughput Bottleneck: Port5
			// | Num Of |   Ports pressure in cycles  |    |
			// |  Uops  |  0  - DV  |  5  |  6  |  7  |    |
			// |   1    |           | 1.0 |     |     | CP | vmovd xmm1, edi
			// |   1    |           | 1.0 |     |     | CP | vpshufb xmm0, xmm0, xmm1
			// |   2    | 1.0       | 1.0 |     |     | CP | vpextrb eax, xmm0, 0x0
			// Total Num Of Uops: 4
			// Block Throughput: 1.00 Cycles
			// Throughput Bottleneck: PORT2_AGU, PORT3_AGU, Port4
			// |    |  Ports pressure in cycles   |  |
			// |Uops| 1 | 2 - D  |3 -  D  | 4 | 5 |  |
			// |2^  |   | 0.5    | 0.5    |1.0|   |CP| vmovaps xmmword ptr [rsp-0x18], xmm0
			// |1   |0.5|        |        |   |0.5|  | lea rax, ptr [rsp-0x18]
			// |1   |   |0.5, 0.5|0.5, 0.5|   |   |CP| mov al, byte ptr [rdi+rax*1]
			// Total Num Of Uops: 4
			return default;
		}
		int idxVal = (int)idxC.ZExtValue;
		// If this is a 256-bit vector result, first extract the 128-bit vector and
		// then extract the element from the 128-bit vector.
		if (vecVT.Is256BitVector || vecVT.Is512BitVector)
		{
			// Get the 128-bit vector.
			vec = Extract128BitVector(vec, idxVal, dag, loc);
			let eltVT = vecVT.Scalar;
			int elemsPerChunk = 128 / eltVT.Bits;
			// Find IdxVal modulo ElemsPerChunk. Since ElemsPerChunk is a power of 2
			// this can be done with a mask.
			idxVal &= elemsPerChunk - 1;
			return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, op.Type, vec, dag.GetVectorIdxConstant((uint64)idxVal, loc));
		}
		let type = op.SimpleType;
		if (type == MVT.i16)
		{
			// If IdxVal is 0, it's cheaper to do a move instead of a pextrw, unless
			// we're going to zero extend the register or fold the store (SSE41 only).
			if ((idxVal == 0) && !MayFoldIntoZeroExtend(op) && !(mSubtarget.HasSSE41 && MayFoldIntoStore(op)))
			{
				if (mSubtarget.HasFP16)
					return op;
				return dag.GetNode(ISD.TRUNCATE, loc, MVT.i16, dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, MVT.i32, dag.GetBitcast(MVT.v4i32, vec), idx));
			}
			let extract = dag.GetNode(X86ISD.PEXTRW, loc, MVT.i32, vec, dag.GetTargetConstant((uint64)idxVal, loc, MVT.i8));
			return dag.GetNode(ISD.TRUNCATE, loc, type, extract);
		}
		if (mSubtarget.HasSSE41)
		{
			let res = LowerEXTRACTVECTORELTSSE4(op, dag);
			if (res.IsValid)
				return res;
		}
		// Only extract a single element from a v16i8 source - determine the common
		// DWORD/WORD that all extractions share, and extract the sub-byte.
		// TODO: Add QWORD MOVQ extraction?
		if (type == MVT.i8)
		{
			let demandedElts = GetExtractedDemandedElts(vec.mNode);
			// Extract either the lowest i32 or any i16, and extract the sub-byte.
			int dWordIdx = idxVal / 4;
			if ((dWordIdx == 0) && ((demandedElts.ZExtValue & ~15UL) == 0))
			{
				var res = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, MVT.i32, dag.GetBitcast(MVT.v4i32, vec), dag.GetVectorIdxConstant((uint64)dWordIdx, loc));
				int shiftVal = (idxVal % 4) * 8;
				if (shiftVal != 0)
					res = dag.GetNode(ISD.SRL, loc, MVT.i32, res, dag.GetConstant((uint64)shiftVal, loc, MVT.i8));
				return dag.GetNode(ISD.TRUNCATE, loc, type, res);
			}
			int wordIdx = idxVal / 2;
			if ((demandedElts.ZExtValue & ~(3UL << (wordIdx * 2))) == 0)
			{
				var res = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, MVT.i16, dag.GetBitcast(MVT.v8i16, vec), dag.GetVectorIdxConstant((uint64)wordIdx, loc));
				int shiftVal = (idxVal % 2) * 8;
				if (shiftVal != 0)
					res = dag.GetNode(ISD.SRL, loc, MVT.i16, res, dag.GetConstant((uint64)shiftVal, loc, MVT.i8));
				return dag.GetNode(ISD.TRUNCATE, loc, type, res);
			}
		}
		if ((type == MVT.f16) || (type.Bits == 32))
		{
			if (idxVal == 0)
				return op;
			// Shuffle the element to the lowest element, then movss or movsh.
			let mask = scope List<int32>()..Resize(vecVT.Count, -1);
			mask[0] = (.)idxVal;
			vec = dag.GetVectorShuffle(vecVT, loc, vec, dag.GetUndef(vecVT), mask);
			return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, vec, dag.GetVectorIdxConstant(0, loc));
		}
		if (type.Bits == 64)
		{
			// FIXME: .td only matches this for <2 x f64>, not <2 x i64> on 32b
			// FIXME: seems like this should be unnecessary if mov{h,l}pd were taught
			//        to match extract_elt for f64.
			if (idxVal == 0)
				return op;
			// UNPCKHPD the element to the lowest double word, then movsd.
			// Note if the lower 64 bits of the result of the UNPCKHPD is then stored
			// to a f64mem, the whole operation is folded into a single MOVHPDmr.
			int32[?] mask = .(1, -1);
			vec = dag.GetVectorShuffle(vecVT, loc, vec, dag.GetUndef(vecVT), mask);
			return dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, vec, dag.GetVectorIdxConstant(0, loc));
		}
		return default;
	}

	/// Insert one bit to mask vector, like v16i1 or v8i1.
	/// AVX-512 feature.
	static SDValue InsertBitToMaskVector(SDValue op, SelectionDAG dag, X86Subtarget subtarget)
	{
		SDLoc loc = op;
		let vec = op[0];
		let elt = op[1];
		let idx = op[2];
		let vecVT = vec.SimpleType;
		if (!(idx.mNode is ConstantSDNode))
		{
			// Non constant index. Extend source and destination,
			// insert element and then truncate the result.
			let numElts = vecVT.Count;
			let extEltVT = (numElts <= 8) ? MVT.Integer(128 / numElts) : MVT.i8;
			let extVecVT = MVT.Vector(extEltVT, numElts);
			let extOp = dag.GetNode(ISD.INSERT_VECTOR_ELT, loc, extVecVT, dag.GetNode(ISD.SIGN_EXTEND, loc, extVecVT, vec), dag.GetNode(ISD.SIGN_EXTEND, loc,
				extEltVT, elt), idx);
			return dag.GetNode(ISD.TRUNCATE, loc, vecVT, extOp);
		}
		// Copy into a k-register, extract to v1i1 and insert_subvector.
		let eltInVec = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v1i1, elt);
		return dag.GetNode(ISD.INSERT_SUBVECTOR, loc, vecVT, vec, eltInVec, idx);
	}

	public SDValue LowerINSERTVECTORELT(SDValue op, SelectionDAG dag)
	{
		let type = op.SimpleType;
		let eltVT = type.Scalar;
		let numElts = type.Count;
		int eltSizeInBits = eltVT.ScalarBits;
		if (eltVT == MVT.i1)
			return InsertBitToMaskVector(op, dag, mSubtarget);
		SDLoc loc = op;
		let n0 = op[0];
		var n1 = op[1];
		var n2 = op[2];
		let n2c = n2.mNode as ConstantSDNode;
		if (eltVT == MVT.bf16)
		{
			let ivt = type.ChangeTypeToInteger();
			let res = dag.GetNode(ISD.INSERT_VECTOR_ELT, loc, ivt, dag.GetBitcast(ivt, n0), dag.GetBitcast(MVT.i16, n1), n2);
			return dag.GetBitcast(type, res);
		}
		if (n2c == null)
		{
			// Variable insertion indices, usually we're better off spilling to stack,
			// but AVX512 can use a variable compare+select by comparing against all
			// possible vector indices, and FP insertion has less gpr->simd traffic.
			if (!(mSubtarget.HasBWI || (mSubtarget.HasAVX512 && (eltSizeInBits >= 32)) || (mSubtarget.HasSSE41 && ((eltVT == MVT.f32) || (eltVT == MVT.f64)))))
				return default;
			let idxSVT = MVT.Integer(eltSizeInBits);
			let idxVT = MVT.Vector(idxSVT, numElts);
			if (!IsTypeLegal(idxSVT) || !IsTypeLegal(idxVT))
				return default;
			let idxExt = dag.GetZExtOrTrunc(n2, loc, idxSVT);
			let idxSplat = dag.GetSplatBuildVector(idxVT, loc, idxExt);
			let eltSplat = dag.GetSplatBuildVector(type, loc, n1);
			let rawIndices = scope List<SDValue>();
			for (int i = 0; i != numElts; i++)
				rawIndices.Add(dag.GetConstant((uint64)i, loc, idxSVT));
			let indices = dag.GetBuildVector(idxVT, loc, rawIndices);
			// inselt N0, N1, N2 --> select (SplatN2 == {0,1,2...}) ? SplatN1 : N0.
			return dag.GetSelectCC(loc, idxSplat, indices, eltSplat, n0, CondCode.SETEQ);
		}
		if (n2c.APIntValue.UGe((uint64)numElts))
			return default;
		let idxVal = n2c.ZExtValue;
		let isZeroElt = IsZeroNode(n1);
		let isAllOnesElt = type.IsInteger && SDPattern.IsAllOnesConstant(n1);
		if (isZeroElt || isAllOnesElt)
		{
			// Lower insertion of v16i8/v32i8/v64i16 -1 elts as an 'OR' blend.
			// We don't deal with i8 0 since it appears to be handled elsewhere.
			if (isAllOnesElt && (((type == MVT.v16i8) && !mSubtarget.HasSSE41) || (((type == MVT.v32i8) || (type == MVT.v16i16)) && !mSubtarget.HasInt256)))
			{
				let zeroCst = dag.GetConstant(0, loc, type.Scalar);
				let onesCst = dag.GetAllOnesConstant(loc, type.Scalar);
				let cstVectorElts = scope List<SDValue>()..Resize(numElts, zeroCst);
				cstVectorElts[(int)idxVal] = onesCst;
				let cstVector = dag.GetBuildVector(type, loc, cstVectorElts);
				return dag.GetNode(ISD.OR, loc, type, n0, cstVector);
			}
			// See if we can do this more efficiently with a blend shuffle with a
			// rematerializable vector.
			if (mSubtarget.HasSSE41 && ((eltSizeInBits >= 16) || (isZeroElt && !type.Is128BitVector)))
			{
				let blendMask = scope List<int32>();
				for (int i = 0; i != numElts; i++)
					blendMask.Add((.)(((uint64)i == idxVal) ? (i + numElts) : i));
				let cstVector = isZeroElt ? GetZeroVector(type, mSubtarget, dag, loc) : GetOnesVector(type, dag, loc);
				return dag.GetVectorShuffle(type, loc, n0, cstVector, blendMask);
			}
		}
		// If the vector is wider than 128 bits, extract the 128-bit subvector, insert
		// into that, and then insert the subvector back into the result.
		if (type.Is256BitVector || type.Is512BitVector)
		{
			// With a 256-bit vector, we can insert into the zero element efficiently
			// using a blend if we have AVX or AVX2 and the right data type.
			if (type.Is256BitVector && (idxVal == 0))
			{
				// TODO: It is worthwhile to cast integer to floating point and back
				// and incur a domain crossing penalty if that's what we'll end up
				// doing anyway after extracting to a 128-bit vector.
				if ((mSubtarget.HasAVX && ((eltVT == MVT.f64) || (eltVT == MVT.f32))) || (mSubtarget.HasAVX2 && ((eltVT == MVT.i32) || (eltVT == MVT.i64))))
				{
					let n1Vec = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, n1);
					return dag.GetNode(X86ISD.BLENDI, loc, type, n0, n1Vec, dag.GetTargetConstant(1, loc, MVT.i8));
				}
			}
			int numEltsIn128 = 128 / eltSizeInBits;
			// If we are not inserting into the low 128-bit vector chunk,
			// then prefer the broadcast+blend sequence.
			// FIXME: relax the profitability check iff all N1 uses are insertions.
			if ((idxVal >= (uint64)numEltsIn128) && ((mSubtarget.HasAVX2 && (eltSizeInBits != 8)) || (mSubtarget.HasAVX && (eltSizeInBits >= 32) &&
				X86ISelHelpers.MayFoldLoad(n1, mSubtarget))))
			{
				let n1SplatVec = dag.GetSplatBuildVector(type, loc, n1);
				let blendMask = scope List<int32>();
				for (int i = 0; i != numElts; i++)
					blendMask.Add((.)(((uint64)i == idxVal) ? (i + numElts) : i));
				return dag.GetVectorShuffle(type, loc, n0, n1SplatVec, blendMask);
			}
			// Get the desired 128-bit vector chunk.
			var v = Extract128BitVector(n0, (int)idxVal, dag, loc);
			// Insert the element into the desired chunk.
			// Since NumEltsIn128 is a power of 2 we can use mask instead of modulo.
			int idxIn128 = (int)(idxVal & (uint64)(numEltsIn128 - 1));
			v = dag.GetNode(ISD.INSERT_VECTOR_ELT, loc, v.Type, v, n1, dag.GetVectorIdxConstant((uint64)idxIn128, loc));
			// Insert the changed part back into the bigger vector
			return Insert128BitVector(n0, v, (int)idxVal, dag, loc);
		}
		// This will be just movw/movd/movq/movsh/movss/movsd.
		if ((idxVal == 0) && SDPattern.IsBuildVectorAllZeros(n0.mNode))
		{
			if ((eltVT == MVT.i32) || (eltVT == MVT.f32) || (eltVT == MVT.f64) || (eltVT == MVT.f16) || (eltVT == MVT.i64))
			{
				n1 = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, n1);
				return GetShuffleVectorZeroOrUndef(n1, 0, true, mSubtarget, dag);
			}
			// We can't directly insert an i8 or i16 into a vector, so zero extend
			// it to i32 first.
			if ((eltVT == MVT.i16) || (eltVT == MVT.i8))
			{
				n1 = dag.GetNode(ISD.ZERO_EXTEND, loc, MVT.i32, n1);
				let shufVT = MVT.Vector(MVT.i32, type.Bits / 32);
				n1 = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, shufVT, n1);
				n1 = GetShuffleVectorZeroOrUndef(n1, 0, true, mSubtarget, dag);
				return dag.GetBitcast(type, n1);
			}
		}
		// Transform it so it match pinsr{b,w} which expects a GR32 as its second
		// argument. SSE41 required for pinsrb.
		if ((type == MVT.v8i16) || ((type == MVT.v16i8) && mSubtarget.HasSSE41))
		{
			int32 opc = 0;
			if (type == MVT.v8i16)
				opc = X86ISD.PINSRW;
			else
				opc = X86ISD.PINSRB;
			n1 = dag.GetNode(ISD.ANY_EXTEND, loc, MVT.i32, n1);
			n2 = dag.GetTargetConstant(idxVal, loc, MVT.i8);
			return dag.GetNode(opc, loc, type, n0, n1, n2);
		}
		if (mSubtarget.HasSSE41)
		{
			if (eltVT == MVT.f32)
			{
				// Bits [7:6] of the constant are the source select. This will always be
				//   zero here. The DAG Combiner may combine an extract_elt index into
				//   these bits. For example (insert (extract, 3), 2) could be matched by
				//   putting the '3' into bits [7:6] of X86ISD::INSERTPS.
				// Bits [5:4] of the constant are the destination select. This is the
				//   value of the incoming immediate.
				// Bits [3:0] of the constant are the zero mask. The DAG Combiner may
				//   combine either bitwise AND or insert of float 0.0 to set these bits.
				let minSize = dag.mMF.mSource.HasMinSize;
				if ((idxVal == 0) && (!minSize || !X86ISelHelpers.MayFoldLoad(n1, mSubtarget)))
				{
					// If this is an insertion of 32-bits into the low 32-bits of
					// a vector, we prefer to generate a blend with immediate rather
					// than an insertps. Blends are simpler operations in hardware and so
					// will always have equal or better performance than insertps.
					// But if optimizing for size and there's a load folding opportunity,
					// generate insertps because blendps does not have a 32-bit memory
					// operand form.
					n1 = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v4f32, n1);
					return dag.GetNode(X86ISD.BLENDI, loc, type, n0, n1, dag.GetTargetConstant(1, loc, MVT.i8));
				}
				// Create this as a scalar to vector..
				n1 = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v4f32, n1);
				return dag.GetNode(X86ISD.INSERTPS, loc, type, n0, n1, dag.GetTargetConstant(idxVal << 4, loc, MVT.i8));
			}
			// PINSR* works with constant index.
			if ((eltVT == MVT.i32) || (eltVT == MVT.i64))
				return op;
		}
		return default;
	}

	static SDValue LowerSCALARTOVECTOR(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		var op;
		SDLoc loc = op;
		let opVT = op.SimpleType;
		// It's always cheaper to replace a xor+movd with xorps and simplifies further
		// combines.
		if (IsZeroNode(op[0]))
			return GetZeroVector(opVT, subtarget, dag, loc);
		// If this is a 256-bit vector result, first insert into a 128-bit
		// vector and then insert into the 256-bit vector.
		if (!opVT.Is128BitVector)
		{
			// Insert into a 128-bit vector.
			int sizeFactor = opVT.Bits / 128;
			let vt128 = MVT.Vector(opVT.Scalar, opVT.Count / sizeFactor);
			op = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, vt128, op[0]);
			// Insert the 128-bit vector.
			return Insert128BitVector(dag.GetUndef(opVT), op, 0, dag, loc);
		}
		// Pass through a v4i32 or V8i16 SCALAR_TO_VECTOR as that's what we use in
		// tblgen.
		if ((opVT == MVT.v4i32) || ((opVT == MVT.v8i16) && subtarget.HasFP16))
			return op;
		let anyExt = dag.GetNode(ISD.ANY_EXTEND, loc, MVT.i32, op[0]);
		return dag.GetBitcast(opVT, dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v4i32, anyExt));
	}

	/// Lower a node with an INSERT_SUBVECTOR opcode.  This may result in a
	/// simple superregister reference or explicit instructions to insert
	/// the upper bits of a vector.
	static SDValue LowerINSERTSUBVECTOR(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		return Insert1BitVector(op, dag, subtarget);
	}

	static SDValue LowerEXTRACTSUBVECTOR(SDValue op, X86Subtarget subtarget, SelectionDAG dag)
	{
		SDLoc loc = op;
		var vec = op[0];
		let idxVal = op.GetConstantOperand(1);
		if (idxVal == 0)
			return op;
		// Extend to natively supported kshift.
		vec = WidenMaskVector(vec, false, subtarget, dag, loc);
		// Shift to the LSB.
		vec = dag.GetNode(X86ISD.KSHIFTR, loc, vec.SimpleType, vec, dag.GetTargetConstant(idxVal, loc, MVT.i8));
		return dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, op.Type, vec, dag.GetVectorIdxConstant(0, loc));
	}
}
