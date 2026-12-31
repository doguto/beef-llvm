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
	SDValue VisitSCALARTOVECTOR(SDNode n)
	{
		let type = n.GetType(0);
		if (!type.IsFixedLengthVector)
			return default;
		// Try to convert a scalar binop with an extracted vector element to a vector
		// binop. This is intended to reduce potentially expensive register moves.
		// TODO: Check if both operands are extracted.
		// TODO: How to prefer scalar/vector ops with multiple uses of the extact?
		// TODO: Generalize this, so it can be called from visitINSERT_VECTOR_ELT().
		let scalar = n[0];
		int32 opcode = scalar.Opcode;
		let vecEltVT = type.Scalar;
		if (scalar.HasOneUse && (scalar.mNode.NumValues == 1) && mTLI.IsBinOp(opcode) && (scalar.Type == vecEltVT) && (scalar[0].Type == vecEltVT) &&
			(scalar[1].Type == vecEltVT) && scalar.mNode.IsOnlyUserOf(scalar[0].mNode) && scalar.mNode.IsOnlyUserOf(scalar[1].mNode) &&
			mDAG.IsSafeToSpeculativelyExecute(opcode) && HasOperation(opcode, type))
		{
			// Match an extract element and get a shuffle mask equivalent.
			let shufMask = scope List<int32>()..Resize(type.Count, -1);
			for (let i in int[?](0, 1))
			{
				// s2v (bo (extelt V, Idx), C) --> shuffle (bo V, C'), {Idx, -1, -1...}
				// s2v (bo C, (extelt V, Idx)) --> shuffle (bo C', V), {Idx, -1, -1...}
				let ee = scalar[i];
				let c = scalar[(i != 0) ? 0 : 1].mNode as ConstantSDNode;
				if ((c != null) && (ee.Opcode == ISD.EXTRACT_VECTOR_ELT) && (ee[0].Type == type) && (ee[1].mNode is ConstantSDNode))
				{
					// Mask = {ExtractIndex, undef, undef....}
					shufMask[0] = (int32)ee.GetConstantOperand(1);
					// Make sure the shuffle is legal if we are crossing lanes.
					if (mTLI.IsShuffleMaskLegal(shufMask, type))
					{
						SDLoc loc = n;
						SDValue[?] v = .(ee[0], mDAG.GetConstant(c.APIntValue, loc, type));
						let vecBO = mDAG.GetNode(opcode, loc, type, v[i], v[1 - i]);
						return mDAG.GetVectorShuffle(type, loc, vecBO, mDAG.GetUndef(type), shufMask);
					}
				}
			}
		}
		// Replace a SCALAR_TO_VECTOR(EXTRACT_VECTOR_ELT(V,C0)) pattern
		// with a VECTOR_SHUFFLE and possible truncate.
		if ((opcode != ISD.EXTRACT_VECTOR_ELT) || !scalar[0].Type.IsFixedLengthVector)
			return default;
		// If we have an implicit truncate, truncate here if it is legal.
		if ((vecEltVT != scalar.Type) && scalar.Type.IsScalarInteger && IsTypeLegal(vecEltVT))
		{
			let val = mDAG.GetNode(ISD.TRUNCATE, scalar, vecEltVT, scalar);
			return mDAG.GetNode(ISD.SCALAR_TO_VECTOR, n, type, val);
		}
		let extIndexC = scalar[1].mNode as ConstantSDNode;
		if (extIndexC == null)
			return default;
		let srcVec = scalar[0];
		let srcVT = srcVec.Type;
		let srcNumElts = srcVT.Count;
		let vtNumElts = type.Count;
		if ((vecEltVT == srcVT.Scalar) && (vtNumElts <= srcNumElts))
		{
			// Create a shuffle equivalent for scalar-to-vector: {ExtIndex, -1, -1, ...}
			let mask = scope List<int32>()..Resize(srcNumElts, -1);
			mask[0] = (int32)extIndexC.ZExtValue;
			let legalShuffle = mTLI.BuildLegalVectorShuffle(srcVT, n, srcVec, mDAG.GetUndef(srcVT), mask, mDAG);
			if (!legalShuffle.IsValid)
				return default;
			// If the initial vector is the same size, the shuffle is the result.
			if (type == srcVT)
				return legalShuffle;
			// If not, shorten the shuffled vector.
			if (vtNumElts != srcNumElts)
			{
				let zeroIdx = mDAG.GetVectorIdxConstant(0, n);
				let subVT = EVT.Vector(srcVT.Scalar, vtNumElts, type.IsScalableVector);
				return mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, n, subVT, legalShuffle, zeroIdx);
			}
		}
		return default;
	}

	SDValue VisitINSERTSUBVECTOR(SDNode n)
	{
		let type = n.GetType(0);
		let n0 = n[0];
		let n1 = n[1];
		let n2 = n[2];
		let insIdx = n.GetConstantOperand(2);
		// Remove insert of UNDEF/POISON.
		if (n1.IsUndef)
		{
			if ((n1.Opcode == ISD.POISON) || (n0.Opcode == ISD.UNDEF))
				return n0;
			return mDAG.GetFreeze(n0);
		}
		// If this is an insert of an extracted vector into an undef/poison vector, we
		// can just use the input to the extract if the types match, and can simplify
		// in some cases even if they don't.
		if (n0.IsUndef && (n1.Opcode == ISD.EXTRACT_SUBVECTOR) && (n1[1] == n2))
		{
			let n1vt = n1.Type;
			let srcVT = n1[0].Type;
			if (srcVT == type)
			{
				// Need to ensure that result isn't more poisonous if skipping both the
				// extract+insert.
				if (n0.Opcode == ISD.POISON)
					return n1[0];
				if (type.IsFixedLengthVector && n1vt.IsFixedLengthVector)
				{
					let subVecNumElts = n1vt.Count;
					let eltMask = APInt.BitsSet(type.Count, (int)insIdx, (int)(insIdx + (uint64)subVecNumElts));
					if (mDAG.IsGuaranteedNotToBePoison(n1[0], ~eltMask))
						return n1[0];
				}
				else if (mDAG.IsGuaranteedNotToBePoison(n1[0]))
					return n1[0];
			}
			// TODO: To remove the zero check, need to adjust the offset to
			// a multiple of the new src type.
			if (SDPattern.IsNullConstant(n2))
			{
				if (type.KnownBitsGE(srcVT) && !(type.IsFixedLengthVector && srcVT.IsScalableVector))
					return mDAG.GetNode(ISD.INSERT_SUBVECTOR, n, type, n0, n1[0], n2);
				else if (srcVT.KnownBitsGE(type) && !(type.IsScalableVector && srcVT.IsFixedLengthVector))
					return mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, n, type, n1[0], n2);
			}
		}
		// Handle case where we've ended up inserting back into the source vector
		// we extracted the subvector from.
		// insert_subvector(N0, extract_subvector(N0, N2), N2) --> N0
		if ((n1.Opcode == ISD.EXTRACT_SUBVECTOR) && (n1[0] == n0) && (n1[1] == n2))
			return n0;
		// Simplify scalar inserts into an undef vector:
		// insert_subvector undef, (splat X), N2 -> splat X
		if (n0.IsUndef && (n1.Opcode == ISD.SPLAT_VECTOR))
		{
			if (mDAG.IsConstantValueOfAnyType(n1[0]) || n1.HasOneUse)
				return mDAG.GetNode(ISD.SPLAT_VECTOR, n, type, n1[0]);
		}
		// insert_subvector (splat X), (splat X), N2 -> splat X
		if ((n0.Opcode == ISD.SPLAT_VECTOR) && (n0.Opcode == n1.Opcode) && (n0[0] == n1[0]))
			return n0;
		// If we are inserting a bitcast value into an undef, with the same
		// number of elements, just use the bitcast input of the extract.
		// i.e. INSERT_SUBVECTOR UNDEF (BITCAST N1) N2 ->
		//        BITCAST (INSERT_SUBVECTOR UNDEF N1 N2)
		if (n0.IsUndef && (n1.Opcode == ISD.BITCAST) && (n1[0].Opcode == ISD.EXTRACT_SUBVECTOR) && (n1[0][1] == n2) && (n1[0][0].Type.Count == type.Count) &&
			(n1[0][0].Type.Bits == type.Bits))
			return mDAG.GetBitcast(type, n1[0][0]);
		// If both N1 and N2 are bitcast values on which insert_subvector
		// would makes sense, pull the bitcast through.
		// i.e. INSERT_SUBVECTOR (BITCAST N0) (BITCAST N1) N2 ->
		//        BITCAST (INSERT_SUBVECTOR N0 N1 N2)
		if ((n0.Opcode == ISD.BITCAST) && (n1.Opcode == ISD.BITCAST))
		{
			let cn0 = n0[0];
			let cn1 = n1[0];
			let cn0vt = cn0.Type;
			let cn1vt = cn1.Type;
			if (cn0vt.IsVector && cn1vt.IsVector && (cn0vt.Scalar == cn1vt.Scalar) && (cn0vt.Count == type.Count))
			{
				let newINSERT = mDAG.GetNode(ISD.INSERT_SUBVECTOR, n, cn0.Type, cn0, cn1, n2);
				return mDAG.GetBitcast(type, newINSERT);
			}
		}
		// Combine INSERT_SUBVECTORs where we are inserting to the same index.
		// INSERT_SUBVECTOR( INSERT_SUBVECTOR( Vec, SubOld, Idx ), SubNew, Idx )
		// --> INSERT_SUBVECTOR( Vec, SubNew, Idx )
		if ((n0.Opcode == ISD.INSERT_SUBVECTOR) && (n0[1].Type == n1.Type) && (n0[2] == n2))
			return mDAG.GetNode(ISD.INSERT_SUBVECTOR, n, type, n0[0], n1, n2);
		// Eliminate an intermediate insert into an undef vector:
		// insert_subvector undef, (insert_subvector undef, X, 0), 0 -->
		// insert_subvector undef, X, 0
		if (n0.IsUndef && (n1.Opcode == ISD.INSERT_SUBVECTOR) && n1[0].IsUndef && SDPattern.IsNullConstant(n1[2]) && SDPattern.IsNullConstant(n2))
			return mDAG.GetNode(ISD.INSERT_SUBVECTOR, n, type, n0, n1[1], n2);
		// Push subvector bitcasts to the output, adjusting the index as we go.
		// insert_subvector(bitcast(v), bitcast(s), c1)
		// -> bitcast(insert_subvector(v, s, c2))
		if ((n0.IsUndef || (n0.Opcode == ISD.BITCAST)) && (n1.Opcode == ISD.BITCAST))
		{
			let n0Src = SDPattern.PeekThroughBitcasts(n0);
			let n1Src = SDPattern.PeekThroughBitcasts(n1);
			let n0SrcSVT = n0Src.Type.Scalar;
			let n1SrcSVT = n1Src.Type.Scalar;
			if ((n0.IsUndef || (n0SrcSVT == n1SrcSVT)) && n0Src.Type.IsVector && n1Src.Type.IsVector)
			{
				EVT newVT = default;
				SDLoc loc = n;
				SDValue newIdx = default;
				let ctx = mDAG.mContext;
				let numElts = type.Count;
				int eltSizeInBits = type.ScalarBits;
				if ((eltSizeInBits % n1SrcSVT.Bits) == 0)
				{
					int scale = eltSizeInBits / n1SrcSVT.Bits;
					newVT = EVT.Vector(n1SrcSVT, numElts * scale, type.IsScalableVector);
					newIdx = mDAG.GetVectorIdxConstant(insIdx * (uint64)scale, loc);
				}
				else if ((n1SrcSVT.Bits % eltSizeInBits) == 0)
				{
					int scale = n1SrcSVT.Bits / eltSizeInBits;
					if ((numElts % scale == 0) && ((insIdx % (uint64)scale) == 0))
					{
						newVT = EVT.Vector(n1SrcSVT, (numElts / scale), type.IsScalableVector);
						newIdx = mDAG.GetVectorIdxConstant(insIdx / (uint64)scale, loc);
					}
				}
				if (newIdx.IsValid && HasOperation(ISD.INSERT_SUBVECTOR, newVT))
				{
					var res = mDAG.GetBitcast(newVT, n0Src);
					res = mDAG.GetNode(ISD.INSERT_SUBVECTOR, loc, newVT, res, n1Src, newIdx);
					return mDAG.GetBitcast(type, res);
				}
			}
		}
		// Canonicalize insert_subvector dag nodes.
		// Example:
		// (insert_subvector (insert_subvector A, Idx0), Idx1)
		// -> (insert_subvector (insert_subvector A, Idx1), Idx0)
		if ((n0.Opcode == ISD.INSERT_SUBVECTOR) && n0.HasOneUse && (n1.Type == n0[1].Type))
		{
			int otherIdx = (int)n0.GetConstantOperand(2);
			if (insIdx < (uint64)otherIdx)
			{
				// Swap nodes.
				let newOp = mDAG.GetNode(ISD.INSERT_SUBVECTOR, n, type, n0[0], n1, n2);
				AddToWorklist(newOp.mNode);
				return mDAG.GetNode(ISD.INSERT_SUBVECTOR, n0.mNode, type, newOp, n0[1], n0[2]);
			}
		}
		// If the input vector is a concatenation, and the insert replaces
		// one of the pieces, we can optimize into a single concat_vectors.
		if ((n0.Opcode == ISD.CONCAT_VECTORS) && n0.HasOneUse && (n0[0].Type == n1.Type) && (n0[0].Type.IsScalableVector == n1.Type.IsScalableVector))
		{
			let factor = n1.Type.Count;
			let ops = scope List<SDValue>(n0.mNode.Operands);
			ops[(int)insIdx / factor] = n1;
			return mDAG.GetNode(ISD.CONCAT_VECTORS, n, type, ops);
		}
		// Simplify source operands based on insertion.
		if (SimplifyDemandedVectorElts(SDValue(n, 0)))
			return SDValue(n, 0);
		return default;
	}

	SDValue VisitFPTOFP16(SDNode n)
	{
		let n0 = n[0];
		// fold (fp_to_fp16 (fp16_to_fp op)) -> op
		if (n0.mNode.mOpcode == ISD.FP16_TO_FP)
			return n0.mNode[0];
		return default;
	}

	SDValue VisitFP16TOFP(SDNode n)
	{
		let flagsInserter = scope SDFlagInserter(mDAG, n);
		let op = n.mOpcode;
		let n0 = n[0];
		// fold fp16_to_fp(op & 0xffff) -> fp16_to_fp(op) or
		// fold bf16_to_fp(op & 0xffff) -> bf16_to_fp(op)
		if (!mTLI.ShouldKeepZExtForFP16Conv() && (n0.mNode.mOpcode == ISD.AND))
		{
			let andConst = GetAsNonOpaqueConstant(n0[1]);
			if ((andConst != null) && (andConst.APIntValue == 0xffff))
				return mDAG.GetNode(op, n, n.GetType(0), n0[0]);
		}
		let castEliminated = EliminateFPCastPair(n);
		if (castEliminated.IsValid)
			return castEliminated;
		// Sometimes constants manage to survive very late in the pipeline, e.g.,
		// because they are wrapped inside the <1 x f16> type. Try one last time to
		// get rid of them.
		let folded = mDAG.FoldConstantArithmetic(n.mOpcode, n, n.GetType(0), SDValue[?](n0));
		return folded;
	}

	SDValue VisitFPTOBF16(SDNode n)
	{
		let n0 = n[0];
		// fold (fp_to_bf16 (bf16_to_fp op)) -> op
		if (n0.mNode.mOpcode == ISD.BF16_TO_FP)
			return n0.mNode[0];
		return default;
	}

	SDValue VisitBF16TOFP(SDNode n) => VisitFP16TOFP(n);

	SDValue VisitVECREDUCE(SDNode n)
	{
		let n0 = n[0];
		let type = n0.Type;
		int32 opcode = n.mOpcode;
		// VECREDUCE over 1-element vector is just an extract.
		if ((type.Count == 1))
		{
			SDLoc loc = n;
			var res = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type.Scalar, n0, mDAG.GetVectorIdxConstant(0, loc));
			if (res.Type != n.GetType(0))
				res = mDAG.GetNode(ISD.ANY_EXTEND, loc, n.GetType(0), res);
			return res;
		}
		// On an boolean vector an and/or reduction is the same as a umin/umax
		// reduction. Convert them if the latter is legal while the former isn't.
		if ((opcode == ISD.VECREDUCE_AND) || (opcode == ISD.VECREDUCE_OR))
		{
			int32 newOpcode = (opcode == ISD.VECREDUCE_AND) ? ISD.VECREDUCE_UMIN : ISD.VECREDUCE_UMAX;
			if (!mTLI.IsOperationLegalOrCustom(opcode, type) && mTLI.IsOperationLegalOrCustom(newOpcode, type) && (mDAG.ComputeNumSignBits(n0) == type.ScalarBits))
				return mDAG.GetNode(newOpcode, n, n.GetType(0), n0);
		}
		// vecreduce_or(insert_subvector(zero or undef, val)) -> vecreduce_or(val)
		// vecreduce_and(insert_subvector(ones or undef, val)) -> vecreduce_and(val)
		if ((n0.Opcode == ISD.INSERT_SUBVECTOR) && mTLI.IsTypeLegal(n0[1].Type))
		{
			let vec = n0[0];
			let subvec = n0[1];
			if (((opcode == ISD.VECREDUCE_OR) && (n0[0].IsUndef || SDPattern.IsNullOrNullSplat(vec))) || ((opcode == ISD.VECREDUCE_AND) &&
				(n0[0].IsUndef || SDPattern.IsAllOnesOrAllOnesSplat(vec))))
				return mDAG.GetNode(opcode, n, n.GetType(0), subvec);
		}
		// vecreduce_or(sext(x)) -> sext(vecreduce_or(x))
		// Same for zext and anyext, and for and/or/xor reductions.
		if (((opcode == ISD.VECREDUCE_OR) || (opcode == ISD.VECREDUCE_AND) || (opcode == ISD.VECREDUCE_XOR)) &&
			((n0.Opcode == ISD.SIGN_EXTEND) || (n0.Opcode == ISD.ZERO_EXTEND) || (n0.Opcode == ISD.ANY_EXTEND)) &&
			mTLI.IsOperationLegalOrCustom(opcode, n0[0].Type))
		{
			let red = mDAG.GetNode(opcode, n, n0[0].Type.Scalar, n0[0]);
			return mDAG.GetNode(n0.Opcode, n, n.GetType(0), red);
		}
		return default;
	}

	SDValue VisitVPFSUB(SDNode n)
	{
		let flagsInserter = scope SDFlagInserter(mDAG, n);
		// FSUB -> FMA combines:
		let fused = VisitFSUBForFMACombine(n);
		if (fused.IsValid)
		{
			AddToWorklist(fused.mNode);
			return fused;
		}
		return default;
	}

	SDValue VisitVPOp(SDNode n)
	{
		if (n.mOpcode == ISD.VP_GATHER)
		{
			let sd = VisitVPGATHER(n);
			if (sd.IsValid)
				return sd;
		}
		if (n.mOpcode == ISD.VP_SCATTER)
		{
			let sd = VisitVPSCATTER(n);
			if (sd.IsValid)
				return sd;
		}
		if (n.mOpcode == ISD.EXPERIMENTAL_VP_STRIDED_LOAD)
		{
			let sd = VisitVPSTRIDEDLOAD(n);
			if (sd.IsValid)
				return sd;
		}
		if (n.mOpcode == ISD.EXPERIMENTAL_VP_STRIDED_STORE)
		{
			let sd = VisitVPSTRIDEDSTORE(n);
			if (sd.IsValid)
				return sd;
		}
		// VP operations in which all vector elements are disabled - either by
		// determining that the mask is all false or that the EVL is 0 - can be
		// eliminated.
		var areAllEltsDisabled = false;
		let evlIdx = ISD.GetVPExplicitVectorLengthIndex(n.mOpcode);
		if (evlIdx.HasValue)
			areAllEltsDisabled |= SDPattern.IsNullConstant(n[evlIdx.Value]);
		let maskIdx = ISD.GetVPMaskIndex(n.mOpcode);
		if (maskIdx.HasValue)
			areAllEltsDisabled |= SDPattern.IsConstantSplatVectorAllZeros(n[maskIdx.Value].mNode);
		// This is the only generic VP combine we support for now.
		if (!areAllEltsDisabled)
		{
			switch (n.mOpcode)
			{
			case ISD.VP_FADD:
				return VisitVPFADD(n);
			case ISD.VP_FSUB:
				return VisitVPFSUB(n);
			case ISD.VP_FMA:
				return VisitFMA(n);
			case ISD.VP_SELECT:
				return VisitVPSELECT(n);
			case ISD.VP_MUL:
				return VisitMUL(n);
			case ISD.VP_SUB:
				return FoldSubCtlzNot(n, mDAG);
			default:
				break;
			}
			return default;
		}
		// Binary operations can be replaced by UNDEF.
		if (ISD.IsVPBinaryOp(n.mOpcode))
			return mDAG.GetUndef(n.GetType(0));
		// VP Memory operations can be replaced by either the chain (stores) or the
		// chain + undef (loads).
		if (let memSD = n as MemSDNode)
		{
			if (memSD.WritesMemory)
				return memSD.Chain;
			return CombineTo(n, mDAG.GetUndef(n.GetType(0)), memSD.Chain);
		}
		// Reduction operations return the start operand when no elements are active.
		if (SDPattern.IsVPReduction(n.mOpcode))
			return n[0];
		return default;
	}

	SDValue VisitGETFPENVMEM(SDNode n)
	{
		let chain = n[0];
		let ptr = n[1];
		let memVT = ((FPStateAccessSDNode)n).mMemoryVT;
		// Check if the memory, where FP state is written to, is used only in a single
		// load operation.
		LoadSDNode ldNode = null;
		for (let u in ptr.mNode.Users)
		{
			if (u == n)
				continue;
			if (let ld = u as LoadSDNode)
			{
				if ((ldNode != null) && (ldNode != ld))
					return default;
				ldNode = ld;
				continue;
			}
			return default;
		}
		if ((ldNode == null) || !ldNode.IsSimple || ldNode.IsIndexed || !ldNode.Offset.IsUndef || (ldNode.mMemoryVT != memVT) ||
			!SDPattern.ReachesChainWithoutSideEffects(ldNode.Chain, SDValue(n, 0)))
			return default;
		// Check if the loaded value is used only in a store operation.
		StoreSDNode stNode = null;
		for (let u in ldNode.Uses)
		{
			if (u.ResNo == 0)
			{
				if (let st = u.mUser as StoreSDNode)
				{
					if (stNode != null)
						return default;
					stNode = st;
				}
				else
					return default;
			}
		}
		if ((stNode == null) || !stNode.IsSimple || stNode.IsIndexed || !stNode.Offset.IsUndef || (stNode.mMemoryVT != memVT) ||
			!SDPattern.ReachesChainWithoutSideEffects(stNode.Chain, SDValue(ldNode, 1)))
			return default;
		// Create new node GET_FPENV_MEM, which uses the store address to write FP
		// environment.
		let res = mDAG.GetGetFPEnv(chain, n, stNode.BasePtr, memVT, stNode.mMMO);
		CombineTo(stNode, res, false);
		return res;
	}

	SDValue VisitSETFPENVMEM(SDNode n)
	{
		let chain = n[0];
		let ptr = n[1];
		let memVT = ((FPStateAccessSDNode)n).mMemoryVT;
		// Check if the address of FP state is used also in a store operation only.
		StoreSDNode stNode = null;
		for (let u in ptr.mNode.Users)
		{
			if (u == n)
				continue;
			if (let st = u as StoreSDNode)
			{
				if ((stNode != null) && (stNode != st))
					return default;
				stNode = st;
				continue;
			}
			return default;
		}
		if ((stNode == null) || !stNode.IsSimple || stNode.IsIndexed || !stNode.Offset.IsUndef || (stNode.mMemoryVT != memVT) ||
			!SDPattern.ReachesChainWithoutSideEffects(chain, SDValue(stNode, 0)))
			return default;
		// Check if the stored value is loaded from some location and the loaded
		// value is used only in the store operation.
		var stValue = stNode.Val;
		let ldNode = stValue.mNode as LoadSDNode;
		if ((ldNode == null) || !ldNode.IsSimple || ldNode.IsIndexed || !ldNode.Offset.IsUndef || (ldNode.mMemoryVT != memVT) ||
			!SDPattern.ReachesChainWithoutSideEffects(stNode.Chain, SDValue(ldNode, 1)))
			return default;
		// Create new node SET_FPENV_MEM, which uses the load address to read FP
		// environment.
		let res = mDAG.GetSetFPEnv(ldNode.Chain, n, ldNode.BasePtr, memVT, ldNode.mMMO);
		return res;
	}

	/// Returns a vector_shuffle if it able to transform an AND to a vector_shuffle
	/// with the destination vector and a zero vector.
	/// e.g. AND V, <0xffffffff, 0, 0xffffffff, 0>. ==>
	///      vector_shuffle V, Zero, <0, 4, 2, 4>
	SDValue XformToShuffleWithZero(SDNode n)
	{
		let type = n.GetType(0);
		let lhs = n[0];
		let rhs = SDPattern.PeekThroughBitcasts(n[1]);
		SDLoc loc = n;
		// Make sure we're not running after operation legalization where it
		// may have custom lowered the vector shuffles.
		if (mLegalOperations)
			return default;
		if (rhs.Opcode != ISD.BUILD_VECTOR)
			return default;
		let rvt = rhs.Type;
		let numElts = rhs.NumOperands;
		// Attempt to create a valid clear mask, splitting the mask into
		// sub elements and checking to see if each is
		// all zeros or all ones - suitable for shuffle masking.
		SDValue BuildClearMask(int split)
		{
			int numSubElts = numElts * split;
			int numSubBits = rvt.ScalarBits / split;
			let indices = scope List<int32>();
			for (int i = 0; i != numSubElts; i++)
			{
				int eltIdx = i / split;
				int subIdx = i % split;
				let elt = rhs[eltIdx];
				// X & undef --> 0 (not undef). So this lane must be converted to choose
				// from the zero constant vector (same as if the element had all 0-bits).
				if (elt.IsUndef)
				{
					indices.Add((int32)(i + numSubElts));
					continue;
				}
				let bits = elt.mNode.BitcastToAPInt();
				if (!bits.HasValue)
					return default;
				var element = bits.Value;
				// Extract the sub element from the constant bit mask.
				if (mDAG.mDataLayout.mBigEndian)
					element = element.Extract(numSubBits, ((split - subIdx) - 1) * numSubBits);
				else
					element = element.Extract(numSubBits, subIdx * numSubBits);
				if (element.IsAllOnes)
					indices.Add((int32)i);
				else if (element.IsZero)
					indices.Add((int32)(i + numSubElts));
				else
					return default;
			}
			// Let's see if the target supports this vector_shuffle.
			let clearSVT = EVT.Integer(numSubBits);
			let clearVT = EVT.Vector(clearSVT, numSubElts);
			if (!mTLI.IsVectorClearMaskLegal(indices, clearVT))
				return default;
			let zero = mDAG.GetConstant(0, loc, clearVT);
			return mDAG.GetBitcast(type, mDAG.GetVectorShuffle(clearVT, loc, mDAG.GetBitcast(clearVT, lhs), zero, indices));
		}
		// Determine maximum split level (byte level masking).
		int maxSplit = 1;
		if ((rvt.ScalarBits % 8) == 0)
			maxSplit = rvt.ScalarBits / 8;
		for (int split = 1; split <= maxSplit; split++)
		{
			if ((rvt.ScalarBits % split) == 0)
			{
				let s = BuildClearMask(split);
				if (s.IsValid)
					return s;
			}
		}
		return default;
	}

	/// If a vector binop is performed on splat values, it may be profitable to
	/// extract, scalarize, and insert/splat.
	SDValue ScalarizeBinOpOfSplats(SDNode n, SelectionDAG dag, SDLoc loc, bool legalTypes)
	{
		let n0 = n[0];
		let n1 = n[1];
		int32 opcode = n.mOpcode;
		let type = n.GetType(0);
		let eltVT = type.Scalar;
		let tli = dag.mTLI;
		// TODO: Remove/replace the extract cost check? If the elements are available
		//       as scalars, then there may be no extract cost. Should we ask if
		//       inserting a scalar back into a vector is cheap instead?
		int index0 = 0;
		int index1 = 0;
		let src0 = dag.GetSplatSourceVector(n0, out index0);
		let src1 = dag.GetSplatSourceVector(n1, out index1);
		// Extract element from splat_vector should be free.
		// TODO: use DAG.isSplatValue instead?
		let isBothSplatVector = (n0.Opcode == ISD.SPLAT_VECTOR) && (n1.Opcode == ISD.SPLAT_VECTOR);
		if (!src0.IsValid || !src1.IsValid || (index0 != index1) || (src0.Type.Scalar != eltVT) || (src1.Type.Scalar != eltVT) || !(isBothSplatVector ||
			tli.IsExtractVecEltCheap(type, index0)) || !tli.IsOperationLegalOrCustom(opcode, legalTypes ? eltVT : tli.GetTypeToTransformTo(eltVT)))
			return default;
		// FIXME: Type legalization can't handle illegal MULHS/MULHU.
		if (((opcode == ISD.MULHS) || (opcode == ISD.MULHU)) && !tli.IsTypeLegal(eltVT))
			return default;
		if ((n0.Opcode == ISD.BUILD_VECTOR) && (n0.Opcode == n1.Opcode))
		{
			// All but one element should have an undef input, which will fold to a
			// constant or undef. Avoid splatting which would over-define potentially
			// undefined elements.
			// bo (build_vec ..undef, X, undef...), (build_vec ..undef, Y, undef...) -->
			//   build_vec ..undef, (bo X, Y), undef...
			let eltsX = scope List<SDValue>();
			let eltsY = scope List<SDValue>();
			let eltsResult = scope List<SDValue>();
			dag.ExtractVectorElements(src0, eltsX);
			dag.ExtractVectorElements(src1, eltsY);
			for (let x in eltsX)
				eltsResult.Add(dag.GetNode(opcode, loc, eltVT, x, eltsY[@x.Index], n.mFlags));
			return dag.GetBuildVector(type, loc, eltsResult);
		}
		let indexC = dag.GetVectorIdxConstant((uint64)index0, loc);
		let x = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, eltVT, src0, indexC);
		let y = dag.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, eltVT, src1, indexC);
		let scalarBO = dag.GetNode(opcode, loc, eltVT, x, y, n.mFlags);
		// bo (splat X, Index), (splat Y, Index) --> splat (bo X, Y), Index
		return dag.GetSplat(type, loc, scalarBO);
	}

	/// Visit a vector cast operation, like FP_EXTEND.
	SDValue SimplifyVCastOp(SDNode n, SDLoc loc)
	{
		let type = n.GetType(0);
		let eltVT = type.Scalar;
		int32 opcode = n.mOpcode;
		let n0 = n[0];
		let tli = mDAG.mTLI;
		// TODO: promote operation might be also good here?
		int index0 = 0;
		let src0 = mDAG.GetSplatSourceVector(n0, out index0);
		if (src0.IsValid && ((n0.Opcode == ISD.SPLAT_VECTOR) || tli.IsExtractVecEltCheap(type, index0)) && tli.IsOperationLegalOrCustom(opcode, eltVT) &&
			tli.PreferScalarizeSplat(n))
		{
			let srcVT = n0.Type;
			let srcEltVT = srcVT.Scalar;
			if (!mLegalTypes || tli.IsTypeLegal(srcEltVT))
			{
				let indexC = mDAG.GetVectorIdxConstant((uint64)index0, loc);
				let elt = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, srcEltVT, src0, indexC);
				let scalarBO = mDAG.GetNode(opcode, loc, eltVT, elt, n.mFlags);
				if (type.IsScalableVector)
					return mDAG.GetSplatVector(type, loc, scalarBO);
				let ops = scope List<SDValue>()..Resize(type.Count, scalarBO);
				return mDAG.GetBuildVector(type, loc, ops);
			}
		}
		return default;
	}

	/// Visit a binary vector operation, like ADD.
	SDValue SimplifyVBinOp(SDNode n, SDLoc loc)
	{
		let type = n.GetType(0);
		var lhs = n[0];
		var rhs = n[1];
		int32 opcode = n.mOpcode;
		let flags = n.mFlags;
		// Move unary shuffles with identical masks after a vector binop:
		// VBinOp (shuffle A, Undef, Mask), (shuffle B, Undef, Mask))
		//   --> shuffle (VBinOp A, B), Undef, Mask
		// This does not require type legality checks because we are creating the
		// same types of operations that are in the original sequence. We do have to
		// restrict ops like integer div that have immediate UB (eg, div-by-zero)
		// though. This code is adapted from the identical transform in instcombine.
		if (mDAG.IsSafeToSpeculativelyExecute(opcode))
		{
			let shuf0 = lhs.mNode as ShuffleVectorSDNode;
			let shuf1 = rhs.mNode as ShuffleVectorSDNode;
			if ((shuf0 != null) && (shuf1 != null) && Algorithms.Equal(shuf0.Mask, shuf1.Mask) && lhs[1].IsUndef && rhs[1].IsUndef &&
				(lhs.HasOneUse || rhs.HasOneUse || (lhs == rhs)))
			{
				let newBinOp = mDAG.GetNode(opcode, loc, type, lhs[0], rhs[0], flags);
				let undefV = lhs[1];
				return mDAG.GetVectorShuffle(type, loc, newBinOp, undefV, shuf0.Mask);
			}
			// Try to sink a splat shuffle after a binop with a uniform constant.
			// This is limited to cases where neither the shuffle nor the constant have
			// undefined elements because that could be poison-unsafe or inhibit
			// demanded elements analysis. It is further limited to not change a splat
			// of an inserted scalar because that may be optimized better by
			// load-folding or other target-specific behaviors.
			if ((SDPattern.IsConstOrConstSplat(rhs) != null) && (shuf0 != null) && Algorithms.AllEqual(shuf0.Mask) && shuf0.HasOneUse && shuf0[1].IsUndef &&
				(shuf0[0].Opcode != ISD.INSERT_VECTOR_ELT))
			{
				// binop (splat X), (splat C) --> splat (binop X, C)
				let x = shuf0[0];
				let newBinOp = mDAG.GetNode(opcode, loc, type, x, rhs, flags);
				return mDAG.GetVectorShuffle(type, loc, newBinOp, mDAG.GetUndef(type), shuf0.Mask);
			}
			if ((SDPattern.IsConstOrConstSplat(lhs) != null) && (shuf1 != null) && Algorithms.AllEqual(shuf1.Mask) && shuf1.HasOneUse && shuf1[1].IsUndef &&
				(shuf1[0].Opcode != ISD.INSERT_VECTOR_ELT))
			{
				// binop (splat C), (splat X) --> splat (binop C, X)
				let x = shuf1[0];
				let newBinOp = mDAG.GetNode(opcode, loc, type, lhs, x, flags);
				return mDAG.GetVectorShuffle(type, loc, newBinOp, mDAG.GetUndef(type), shuf1.Mask);
			}
		}
		// The following pattern is likely to emerge with vector reduction ops. Moving
		// the binary operation ahead of insertion may allow using a narrower vector
		// instruction that has better performance than the wide version of the op:
		// VBinOp (ins undef, X, Z), (ins undef, Y, Z) --> ins VecC, (VBinOp X, Y), Z
		if ((lhs.Opcode == ISD.INSERT_SUBVECTOR) && lhs[0].IsUndef && (rhs.Opcode == ISD.INSERT_SUBVECTOR) && rhs[0].IsUndef && (lhs[2] == rhs[2]) &&
			(lhs.HasOneUse || rhs.HasOneUse))
		{
			let x = lhs[1];
			let y = rhs[1];
			let z = lhs[2];
			let narrowVT = x.Type;
			if ((narrowVT == y.Type) && mTLI.IsOperationLegalOrCustomOrPromote(opcode, narrowVT, mLegalOperations))
			{
				// (binop undef, undef) may not return undef, so compute that result.
				let vecC = mDAG.GetNode(opcode, loc, type, mDAG.GetUndef(type), mDAG.GetUndef(type));
				let narrowBO = mDAG.GetNode(opcode, loc, narrowVT, x, y);
				return mDAG.GetNode(ISD.INSERT_SUBVECTOR, loc, type, vecC, narrowBO, z);
			}
		}
		// Make sure all but the first op are undef or constant.
		bool ConcatWithConstantOrUndef(SDValue concat) => (concat.Opcode == ISD.CONCAT_VECTORS) &&
			Algorithms.AllOf(concat.mNode.Operands.Skip(1), scope (op) => op.IsUndef || SDPattern.IsBuildVectorOfConstants(op.mNode));
		// The following pattern is likely to emerge with vector reduction ops. Moving
		// the binary operation ahead of the concat may allow using a narrower vector
		// instruction that has better performance than the wide version of the op:
		// VBinOp (concat X, undef/constant), (concat Y, undef/constant) -->
		//   concat (VBinOp X, Y), VecC
		if (ConcatWithConstantOrUndef(lhs) && ConcatWithConstantOrUndef(rhs) && (lhs.HasOneUse || rhs.HasOneUse))
		{
			let narrowVT = lhs[0].Type;
			if ((narrowVT == rhs[0].Type) && mTLI.IsOperationLegalOrCustomOrPromote(opcode, narrowVT))
			{
				let numOperands = lhs.NumOperands;
				let concatOps = scope List<SDValue>();
				for (int i = 0; i != numOperands; i++)
				{
					// This constant fold for operands 1 and up.
					concatOps.Add(mDAG.GetNode(opcode, loc, narrowVT, lhs[i], rhs[i]));
				}
				return mDAG.GetNode(ISD.CONCAT_VECTORS, loc, type, concatOps);
			}
		}
		let v = ScalarizeBinOpOfSplats(n, mDAG, loc, mLegalTypes);
		if (v.IsValid)
			return v;
		return default;
	}
}
