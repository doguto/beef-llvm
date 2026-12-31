// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86ISelLowering.cpp (combines of sums and subvectors)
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
	static SDValue CombineCONCATVECTORS(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		let type = n.GetType(0);
		let srcVT = n[0].Type;
		let tli = dag.mTLI;
		let ops = scope List<SDValue>(n.Operands);
		if (type.Scalar == MVT.i1)
		{
			// Attempt to constant fold.
			int subSizeInBits = srcVT.Bits;
			var constant = APInt.Zero(type.Bits);
			let e = ops.Count;
			for (int i = 0; i != e; ++i)
			{
				let c = SDPattern.PeekThroughBitcasts(ops[i]).mNode as ConstantSDNode;
				if (c == null)
					break;
				constant.InsertBits(c.APIntValue, i * subSizeInBits);
				if (i == (e - 1))
				{
					let intVT = EVT.Integer(type.Bits);
					if (tli.IsTypeLegal(intVT))
						return dag.GetBitcast(type, dag.GetConstant(constant, n, intVT));
				}
			}
			// Attempt to merge comparison/logic ops if the type is legal.
			if (tli.IsTypeLegal(type) && (AllOf(ops, scope (op) => op.Opcode == ISD.SETCC) || AllOf(ops, scope (op) => op.Opcode == X86ISD.CMPM) ||
				AllOf(ops, scope (op) => ISD.IsBitwiseLogicOp(op.Opcode))))
			{
				let r = CombineConcatVectorOps(n, type.Simple, ops, dag, subtarget);
				if (r.IsValid)
					return r;
			}
			// Don't do anything else for i1 vectors.
			return default;
		}
		if (subtarget.HasAVX && tli.IsTypeLegal(type) && tli.IsTypeLegal(srcVT))
		{
			let r = CombineConcatVectorOps(n, type.Simple, ops, dag, subtarget);
			if (r.IsValid)
				return r;
		}
		return default;
	}

	static SDValue CombineINSERTSUBVECTOR(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		if (dci.IsBeforeLegalizeOps)
			return default;
		let opVT = n.GetSimpleType(0);
		let isI1Vector = opVT.Scalar == MVT.i1;
		SDLoc loc = n;
		var vec = n[0];
		var subVec = n[1];
		let idxVal = n.GetConstantOperand(2);
		let subVecVT = subVec.SimpleType;
		let vecNumElts = opVT.Count;
		let subVecNumElts = subVecVT.Count;
		if (vec.IsUndef && subVec.IsUndef)
			return dag.GetUndef(opVT);
		// Inserting undefs/zeros into zeros/undefs is a zero vector.
		if ((vec.IsUndef || SDPattern.IsBuildVectorAllZeros(vec.mNode)) && (subVec.IsUndef || SDPattern.IsBuildVectorAllZeros(subVec.mNode)))
			return GetZeroVector(opVT, subtarget, dag, loc);
		if (SDPattern.IsBuildVectorAllZeros(vec.mNode))
		{
			// If we're inserting into a zero vector and then into a larger zero vector,
			// just insert into the larger zero vector directly.
			if ((subVec.Opcode == ISD.INSERT_SUBVECTOR) && SDPattern.IsBuildVectorAllZeros(subVec[0].mNode))
			{
				let idx2Val = subVec.GetConstantOperand(2);
				return dag.GetNode(ISD.INSERT_SUBVECTOR, loc, opVT, GetZeroVector(opVT, subtarget, dag, loc), subVec[1], dag.GetVectorIdxConstant(idxVal + idx2Val,
					loc));
			}
			// If we're inserting into a zero vector and our input was extracted from an
			// insert into a zero vector of the same type and the extraction was at
			// least as large as the original insertion. Just insert the original
			// subvector into a zero vector.
			if ((subVec.Opcode == ISD.EXTRACT_SUBVECTOR) && (idxVal == 0) && SDPattern.IsNullConstant(subVec[1]) && (subVec[0].Opcode == ISD.INSERT_SUBVECTOR))
			{
				let ins = subVec[0];
				if (SDPattern.IsNullConstant(ins[2]) && SDPattern.IsBuildVectorAllZeros(ins[0].mNode) && (ins[1].Bits <= subVecVT.Bits))
					return dag.GetNode(ISD.INSERT_SUBVECTOR, loc, opVT, GetZeroVector(opVT, subtarget, dag, loc), ins[1], n[2]);
			}
		}
		// Stop here if this is an i1 vector.
		if (isI1Vector)
			return default;
		// Eliminate an intermediate vector widening:
		// insert_subvector X, (insert_subvector undef, Y, 0), Idx -->
		// insert_subvector X, Y, Idx
		// TODO: This is a more general version of a DAGCombiner fold, can we move it
		// there?
		if ((subVec.Opcode == ISD.INSERT_SUBVECTOR) && subVec[0].IsUndef && SDPattern.IsNullConstant(subVec[2]))
			return dag.GetNode(ISD.INSERT_SUBVECTOR, loc, opVT, vec, subVec[1], n[2]);
		// If this is an insert of an extract, combine to a shuffle. Don't do this
		// if the insert or extract can be represented with a subregister operation.
		if ((subVec.Opcode == ISD.EXTRACT_SUBVECTOR) && (subVec[0].SimpleType == opVT) &&
			((idxVal != 0) || !(vec.IsUndef || SDPattern.IsBuildVectorAllZeros(vec.mNode))))
		{
			let extSrc = subVec[0];
			int extIdxVal = (int)subVec.GetConstantOperand(1);
			// Create a shuffle mask matching the extraction and insertion.
			let mask = scope List<int32>()..Resize(vecNumElts);
			Iota(mask, 0, mask.Count, 0);
			Iota(mask, (int)idxVal, (int)idxVal + subVecNumElts, extIdxVal + vecNumElts);
			if (extIdxVal != 0)
				return dag.GetVectorShuffle(opVT, loc, vec, extSrc, mask);
			// See if we can use a blend instead of extract/insert pair.
			let blendMask = scope List<int32>()..Resize(vecNumElts);
			Iota(blendMask, 0, blendMask.Count, 0);
			Iota(blendMask, (int)idxVal, (int)idxVal + subVecNumElts, vecNumElts + (int)idxVal);
			if (IsShuffleEquivalent(mask, blendMask, vec, extSrc) && (vecNumElts == (2 * subVecNumElts)))
			{
				if (opVT.Is256BitVector && subVecVT.Is128BitVector)
				{
					let blend = dag.GetNode(X86ISD.BLENDI, loc, MVT.v8f32, dag.GetBitcast(MVT.v8f32, vec), dag.GetBitcast(MVT.v8f32, extSrc),
						dag.GetTargetConstant((idxVal == 0) ? 0x0F : 0xF0, loc, MVT.i8));
					return dag.GetBitcast(opVT, blend);
				}
				else if (opVT.Is512BitVector && subVecVT.Is256BitVector)
				{
					let shufVT = opVT.IsInteger ? MVT.v8i64 : MVT.v8f64;
					let lo = dag.GetBitcast(shufVT, (idxVal == 0) ? extSrc : vec);
					let hi = dag.GetBitcast(shufVT, (idxVal == 0) ? vec : extSrc);
					let shuffle = dag.GetNode(X86ISD.SHUF128, loc, shufVT, lo, hi, GetV4X86ShuffleImm8ForMask(int32[?](0, 1, 2, 3), loc, dag));
					return dag.GetBitcast(opVT, shuffle);
				}
			}
		}
		// Match concat_vector style patterns.
		let subVectorOps = scope List<SDValue>();
		if (CollectConcatOps(n, subVectorOps, dag))
		{
			let fold = CombineConcatVectorOps(loc, opVT, subVectorOps, dag, subtarget);
			if (fold.IsValid)
				return fold;
			// If we're inserting all zeros into the upper half, change this to
			// a concat with zero. We will match this to a move
			// with implicit upper bit zeroing during isel.
			// We do this here because we don't want combineConcatVectorOps to
			// create INSERT_SUBVECTOR from CONCAT_VECTORS.
			if ((subVectorOps.Count == 2) && SDPattern.IsBuildVectorAllZeros(subVectorOps[1].mNode))
				return dag.GetNode(ISD.INSERT_SUBVECTOR, loc, opVT, GetZeroVector(opVT, subtarget, dag, loc), subVectorOps[0], dag.GetVectorIdxConstant(0, loc));
			// Attempt to recursively combine to a shuffle.
			if (AllOf(subVectorOps, scope (subOp) => IsTargetShuffle(SDPattern.PeekThroughBitcasts(subOp).Opcode)))
			{
				let op = SDValue(n, 0);
				let res = CombineX86ShufflesRecursively(op, dag, subtarget);
				if (res.IsValid)
					return res;
			}
		}
		// If this is a broadcast insert into an upper undef, use a larger broadcast.
		if (vec.IsUndef && (idxVal != 0) && (subVec.Opcode == X86ISD.VBROADCAST))
			return dag.GetNode(X86ISD.VBROADCAST, loc, opVT, subVec[0]);
		// If this is a broadcast load inserted into an upper undef, use a larger
		// broadcast load.
		if (vec.IsUndef && (idxVal != 0) && subVec.HasOneUse && (subVec.Opcode == X86ISD.VBROADCAST_LOAD))
		{
			let memIntr = (MemIntrinsicSDNode)subVec.mNode;
			return GetBROADCASTLOAD(X86ISD.VBROADCAST_LOAD, loc, opVT, memIntr.mMemoryVT, memIntr, 0, dag);
		}
		// If we're splatting the lower half subvector of a full vector load into the
		// upper half, attempt to create a subvector broadcast.
		if ((((int)idxVal) == (vecNumElts / 2)) && (vec.Bits == 2 * subVec.Bits))
		{
			let vecLd = vec.mNode as LoadSDNode;
			let subLd = subVec.mNode as LoadSDNode;
			if ((vecLd != null) && (subLd != null) && dag.AreNonVolatileConsecutiveLoads(subLd, vecLd, subVec.Bits / 8, 0))
			{
				let bcastLd = GetBROADCASTLOAD(X86ISD.SUBV_BROADCAST_LOAD, loc, opVT, subVecVT, subLd, 0, dag);
				let newSubVec = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, subVecVT, bcastLd, dag.GetVectorIdxConstant(0, loc));
				dci.CombineTo(subLd, newSubVec, bcastLd.GetValue(1));
				return bcastLd;
			}
		}
		// Attempt to constant fold (if we're not widening).
		if (!vec.IsUndef && !SDPattern.IsBuildVectorAllZeros(vec.mNode))
		{
			int eltSizeInBits = opVT.ScalarBits;
			APInt vecUndefElts = default;
			APInt subUndefElts = default;
			let vecEltBits = scope List<APInt>();
			let subEltBits = scope List<APInt>();
			if (GetTargetConstantBitsFromNode(vec, eltSizeInBits, ref vecUndefElts, vecEltBits) &&
				GetTargetConstantBitsFromNode(subVec, eltSizeInBits, ref subUndefElts, subEltBits))
			{
				vecUndefElts.InsertBits(subUndefElts, (int)idxVal);
				for (int i < subEltBits.Count)
					vecEltBits[(int)idxVal + i] = subEltBits[i];
				return GetConstVector(vecEltBits, vecUndefElts, opVT, dag, loc);
			}
		}
		// Attempt to recursively combine to a shuffle.
		if (IsTargetShuffle(SDPattern.PeekThroughBitcasts(vec).Opcode) && IsTargetShuffle(SDPattern.PeekThroughBitcasts(subVec).Opcode))
		{
			let op = SDValue(n, 0);
			let res = CombineX86ShufflesRecursively(op, dag, subtarget);
			if (res.IsValid)
				return res;
		}
		// Match insertion of subvector load that perfectly aliases a base load.
		if (((idxVal % (uint64)subVecNumElts) == 0) && SDPattern.IsNormalLoad(vec.mNode) && SDPattern.IsNormalLoad(subVec.mNode) &&
			dag.AreNonVolatileConsecutiveLoads((LoadSDNode)subVec.mNode, (LoadSDNode)vec.mNode, subVec.Bits / 8, (int)(idxVal / (uint64)subVecNumElts)))
			return vec;
		return default;
	}

	/// If we are extracting a subvector of a vector select and the select condition
	/// is composed of concatenated vectors, try to narrow the select width. This
	/// is a common pattern for AVX1 integer code because 256-bit selects may be
	/// legal, but there is almost no integer math/logic available for 256-bit.
	/// This function should only be called with legal types (otherwise, the calls
	/// to get simple value types will assert).
	static SDValue NarrowExtractedVectorSelect(SDNode ext, SDLoc loc, SelectionDAG dag)
	{
		let sel = ext[0];
		if ((sel.Opcode != ISD.VSELECT) || !IsFreeToSplitVector(sel[0], dag))
			return default;
		// Note: We assume simple value types because this should only be called with
		//       legal operations/types.
		// TODO: This can be extended to handle extraction to 256-bits.
		let type = ext.GetSimpleType(0);
		if (!type.Is128BitVector)
			return default;
		let selCondVT = sel[0].SimpleType;
		if (!selCondVT.Is256BitVector && !selCondVT.Is512BitVector)
			return default;
		let wideVT = ext[0].SimpleType;
		let selVT = sel.SimpleType;
		let selElts = selVT.Count;
		let castedElts = wideVT.Count;
		int extIdx = (int)ext.GetConstantOperand(1);
		if ((selElts % castedElts) == 0)
		{
			// The select has the same or more (narrower) elements than the extract
			// operand. The extraction index gets scaled by that factor.
			extIdx *= selElts / castedElts;
		}
		else if ((castedElts % selElts) == 0)
		{
			// The select has less (wider) elements than the extract operand. Make sure
			// that the extraction index can be divided evenly.
			int indexDivisor = castedElts / selElts;
			if ((extIdx % indexDivisor) != 0)
				return default;
			extIdx /= indexDivisor;
		}
		else
			Runtime.FatalError("Element count of simple vector types are not divisible?");
		int narrowingFactor = wideVT.Bits / type.Bits;
		int narrowElts = selElts / narrowingFactor;
		let narrowSelVT = MVT.Vector(selVT.Scalar, narrowElts);
		let extCond = Extract128BitVector(sel[0], extIdx, dag, loc);
		let extT = Extract128BitVector(sel[1], extIdx, dag, loc);
		let extF = Extract128BitVector(sel[2], extIdx, dag, loc);
		let narrowSel = dag.GetSelect(loc, narrowSelVT, extCond, extT, extF);
		return dag.GetBitcast(type, narrowSel);
	}

	static SDValue CombineEXTRACTSUBVECTOR(SDNode n, SelectionDAG dag, DAGCombinerInfo dci, X86Subtarget subtarget)
	{
		if (!(n.GetType(0).IsSimple))
			return default;
		let type = n.GetSimpleType(0);
		var inVec = n[0];
		int idxVal = (int)n.GetConstantOperand(1);
		let inVecVT = inVec.Type;
		int sizeInBits = type.Bits;
		int inSizeInBits = inVecVT.Bits;
		let numSubElts = type.Count;
		let numInElts = inVecVT.Count;
		let tli = dag.mTLI;
		SDLoc loc = n;
		// For AVX1 only, if we are extracting from a 256-bit and+not (which will
		// eventually get combined/lowered into ANDNP) with a concatenated operand,
		// split the 'and' into 128-bit ops to avoid the concatenate and extract.
		// We let generic combining take over from there to simplify the
		// insert/extract and 'not'.
		// This pattern emerges during AVX1 legalization. We handle it before lowering
		// to avoid complications like splitting constant vector loads.
		if (subtarget.HasAVX && !subtarget.HasAVX2 && tli.IsTypeLegal(inVecVT) && (inSizeInBits == 256) && (inVec.Opcode == ISD.AND))
		{
			bool IsConcatenatedNot(SDValue v)
			{
				var v;
				v = SDPattern.PeekThroughBitcasts(v);
				if (!SDPattern.IsBitwiseNot(v))
					return false;
				let notOp = v.mNode[0];
				return SDPattern.PeekThroughBitcasts(notOp).Opcode == ISD.CONCAT_VECTORS;
			}
			if (IsConcatenatedNot(inVec[0]) || IsConcatenatedNot(inVec[1]))
			{
				// extract (and v4i64 X, (not (concat Y1, Y2))), n -> andnp v2i64 X(n), Y1
				return dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, SplitVectorIntBinary(inVec, dag, loc), n[1]);
			}
		}
		if (dci.IsBeforeLegalizeOps)
			return default;
		let v = NarrowExtractedVectorSelect(n, loc, dag);
		if (v.IsValid)
			return v;
		if (SDPattern.IsBuildVectorAllZeros(inVec.mNode))
			return GetZeroVector(type, subtarget, dag, loc);
		if (SDPattern.IsBuildVectorAllOnes(inVec.mNode))
		{
			if (type.Scalar == MVT.i1)
				return dag.GetConstant(1, loc, type);
			return GetOnesVector(type, dag, loc);
		}
		if (inVec.Opcode == ISD.BUILD_VECTOR)
			return dag.GetBuildVector(type, loc, ((Span<SDValue>)scope List<SDValue>(inVec.mNode.Operands)).Slice((int)idxVal, numSubElts));
		// EXTRACT_SUBVECTOR(EXTRACT_SUBVECTOR(V,C1)),C2) - EXTRACT_SUBVECTOR(V,C1+C2)
		if ((idxVal != 0) && (inVec.Opcode == ISD.EXTRACT_SUBVECTOR) && inVec.HasOneUse && tli.IsTypeLegal(type) && tli.IsTypeLegal(inVec[0].Type))
		{
			int newIdx = (int)((uint64)idxVal + inVec.GetConstantOperand(1));
			return ExtractSubVector(inVec[0], newIdx, dag, loc, sizeInBits);
		}
		// EXTRACT_SUBVECTOR(INSERT_SUBVECTOR(SRC,SUB,C1),C2)
		// --> INSERT_SUBVECTOR(EXTRACT_SUBVECTOR(SRC,C2),SUB,C1-C2)
		// iff SUB is entirely contained in the extraction.
		if ((type.Scalar != MVT.i1) && tli.IsTypeLegal(type) && (inVec.Opcode == ISD.INSERT_SUBVECTOR) && inVec.HasOneUse)
		{
			let src = inVec[0];
			let sub = inVec[1];
			let subVT = sub.Type;
			let insIdx = inVec.GetConstantOperand(2);
			if (((uint64)idxVal <= insIdx) && ((uint64)(idxVal + numSubElts) >= (insIdx + (uint64)subVT.Count)))
			{
				let newSrc = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, src, dag.GetVectorIdxConstant((uint64)idxVal, loc));
				return dag.GetNode(ISD.INSERT_SUBVECTOR, loc, type, newSrc, sub, dag.GetVectorIdxConstant(insIdx - (uint64)idxVal, loc));
			}
		}
		// If we're extracting an upper subvector see if we'd get the same elements if
		// we extracted the lowest subvector instead which should allow
		// SimplifyDemandedVectorElts do more simplifications.
		if (idxVal != 0)
		{
			var allEquiv = true;
			for (int i < numSubElts)
				allEquiv &= IsElementEquivalent(numInElts, inVec, inVec, i, i + (int)idxVal);
			if (allEquiv)
				return ExtractSubVector(inVec, 0, dag, loc, sizeInBits);
		}
		// Check if we're extracting a whole broadcasted subvector.
		if (inVec.Opcode == X86ISD.SUBV_BROADCAST_LOAD)
		{
			let memIntr = (MemIntrinsicSDNode)inVec.mNode;
			let memVT = memIntr.mMemoryVT;
			if (memVT == type)
			{
				// If this is the only use, we can replace with a regular load (this may
				// have been missed by SimplifyDemandedVectorElts due to extra uses of the
				// memory chain).
				if (inVec.HasOneUse)
				{
					let ld = dag.GetLoad(memVT, loc, memIntr.Chain, memIntr.BasePtr, memIntr.mMMO);
					dag.MakeEquivalentMemoryOrdering(SDValue(memIntr, 1), ld.GetValue(1));
					return ld;
				}
			}
		}
		// Attempt to extract from the source of a shuffle vector.
		if (((inSizeInBits % sizeInBits) == 0) && ((idxVal % numSubElts) == 0))
		{
			let shuffleMask = scope List<int32>();
			let scaledMask = scope List<int32>();
			let shuffleInputs = scope List<SDValue>();
			int numSubVecs = inSizeInBits / sizeInBits;
			// Decode the shuffle mask and scale it so its shuffling subvectors.
			if (GetTargetShuffleInputs(inVec, shuffleInputs, shuffleMask, dag) && ScaleShuffleElements(shuffleMask, numSubVecs, scaledMask))
			{
				int subVecIdx = idxVal / numSubElts;
				if (scaledMask[subVecIdx] == cSentinelUndef)
					return dag.GetUndef(type);
				if (scaledMask[subVecIdx] == cSentinelZero)
					return GetZeroVector(type, subtarget, dag, loc);
				let src = shuffleInputs[scaledMask[subVecIdx] / numSubVecs];
				if (src.Bits == inSizeInBits)
				{
					int srcSubVecIdx = scaledMask[subVecIdx] % numSubVecs;
					int srcEltIdx = srcSubVecIdx * numSubElts;
					return ExtractSubVector(dag.GetBitcast(inVecVT, src), srcEltIdx, dag, loc, sizeInBits);
				}
			}
		}
		bool IsExtractFree(SDValue v)
		{
			var v;
			if (v.HasOneUse)
			{
				v = SDPattern.PeekThroughOneUseBitcasts(v);
				if (v.Opcode == ISD.LOAD)
					return true;
			}
			v = SDPattern.PeekThroughBitcasts(v);
			if (SDPattern.IsBuildVectorOfConstants(v.mNode))
				return true;
			if (SDPattern.IsBuildVectorOfConstantFPs(v.mNode))
				return true;
			return v.IsUndef;
		}
		// If we're extracting the lowest subvector and we're the only user,
		// we may be able to perform this with a smaller vector width.
		int32 inOpcode = inVec.Opcode;
		if (inVec.HasOneUse)
		{
			if ((idxVal == 0) && (type == MVT.v2f64) && (inVecVT == MVT.v4f64))
			{
				// v2f64 CVTDQ2PD(v4i32).
				if ((inOpcode == ISD.SINT_TO_FP) && (inVec[0].Type == MVT.v4i32))
					return dag.GetNode(X86ISD.CVTSI2P, loc, type, inVec[0]);
				// v2f64 CVTUDQ2PD(v4i32).
				if ((inOpcode == ISD.UINT_TO_FP) && subtarget.HasVLX && (inVec[0].Type == MVT.v4i32))
					return dag.GetNode(X86ISD.CVTUI2P, loc, type, inVec[0]);
				// v2f64 CVTPS2PD(v4f32).
				if ((inOpcode == ISD.FP_EXTEND) && (inVec[0].Type == MVT.v4f32))
					return dag.GetNode(X86ISD.VFPEXT, loc, type, inVec[0]);
			}
			// v4i32 CVTPS2DQ(v4f32) / CVTPS2UDQ(v4f32).
			// v4f32 CVTDQ2PS(v4i32) / CVTUDQ2PS(v4i32).
			if (((inOpcode == ISD.FP_TO_SINT) || (inOpcode == ISD.SINT_TO_FP) || (((inOpcode == ISD.FP_TO_UINT) || (inOpcode == ISD.UINT_TO_FP)) &&
				subtarget.HasVLX)) && ((type == MVT.v4i32) || (type == MVT.v4f32)))
			{
				let src = inVec[0];
				if (src.Type.ScalarBits == 32)
					return dag.GetNode(inOpcode, loc, type, ExtractSubVector(src, idxVal, dag, loc, sizeInBits));
			}
			if ((idxVal == 0) && (SDPattern.IsExtOpcode(inOpcode) || SDPattern.IsExtVecInRegOpcode(inOpcode)) && ((sizeInBits == 128) || (sizeInBits == 256)) &&
				(inVec[0].Bits >= sizeInBits))
			{
				var ext = inVec[0];
				if (ext.Bits > sizeInBits)
					ext = ExtractSubVector(ext, 0, dag, loc, sizeInBits);
				int32 extOp = (int32)SelectionDAG.GetOpcodeExtendVectorInReg(inOpcode);
				return dag.GetNode(extOp, loc, type, ext);
			}
			if ((idxVal == 0) && (inOpcode == ISD.VSELECT) && inVec[0].Type.Is256BitVector && inVec[1].Type.Is256BitVector && inVec[2].Type.Is256BitVector)
			{
				let ext0 = ExtractSubVector(inVec[0], 0, dag, loc, 128);
				let ext1 = ExtractSubVector(inVec[1], 0, dag, loc, 128);
				let ext2 = ExtractSubVector(inVec[2], 0, dag, loc, 128);
				return dag.GetNode(inOpcode, loc, type, ext0, ext1, ext2);
			}
			if ((idxVal == 0) && (inOpcode == ISD.TRUNCATE) && subtarget.HasVLX && ((sizeInBits == 128) || (sizeInBits == 256)))
			{
				let inVecSrc = inVec[0];
				int scale = inVecSrc.Bits / inSizeInBits;
				let ext = ExtractSubVector(inVecSrc, 0, dag, loc, scale * sizeInBits);
				return dag.GetNode(inOpcode, loc, type, ext);
			}
			if ((sizeInBits == 128) || (sizeInBits == 256))
			{
				switch (inOpcode)
				{
				case X86ISD.MOVDDUP:
					return dag.GetNode(inOpcode, loc, type, ExtractSubVector(inVec[0], idxVal, dag, loc, sizeInBits));
				case X86ISD.PSHUFD, X86ISD.VPERMILPI:
					if (inVec[0].HasOneUse)
					{
						uint64 m = inVec.GetConstantOperand(1) & 255;
						m = (type.ScalarBits < 64) ? m : (m >> idxVal);
						return dag.GetNode(inOpcode, loc, type, ExtractSubVector(inVec[0], idxVal, dag, loc, sizeInBits), dag.GetTargetConstant(m, loc, MVT.i8));
					}
				case X86ISD.PCMPEQ, X86ISD.PCMPGT, X86ISD.UNPCKH, X86ISD.UNPCKL:
					if (IsExtractFree(inVec[0]) || IsExtractFree(inVec[1]))
					{
						return dag.GetNode(inOpcode, loc, type, ExtractSubVector(inVec[0], idxVal, dag, loc, sizeInBits), ExtractSubVector(inVec[1], idxVal, dag, loc,
							sizeInBits));
					}
				case X86ISD.CMPP:
					if (IsExtractFree(inVec[0]) || IsExtractFree(inVec[1]))
					{
						return dag.GetNode(inOpcode, loc, type, ExtractSubVector(inVec[0], idxVal, dag, loc, sizeInBits), ExtractSubVector(inVec[1], idxVal, dag, loc,
							sizeInBits), inVec[2]);
					}
				case X86ISD.BLENDI:
					if (IsExtractFree(inVec[0]) || IsExtractFree(inVec[1]))
					{
						uint64 m = inVec.GetConstantOperand(2) & 255;
						m = (type.Scalar == MVT.i16) ? m : (m >> idxVal);
						return dag.GetNode(inOpcode, loc, type, ExtractSubVector(inVec[0], idxVal, dag, loc, sizeInBits), ExtractSubVector(inVec[1], idxVal, dag, loc,
							sizeInBits), dag.GetTargetConstant(m, loc, MVT.i8));
					}
				case X86ISD.VPERMV:
					if (idxVal != 0)
					{
						var mask = inVec[0];
						let src = inVec[1];
						mask = ExtractSubVector(mask, idxVal, dag, loc, sizeInBits);
						mask = WidenSubVector(mask, false, subtarget, dag, loc, inSizeInBits);
						let shuffle = dag.GetNode(inOpcode, loc, inVecVT, mask, src);
						return ExtractSubVector(shuffle, 0, dag, loc, sizeInBits);
					}
				case X86ISD.VPERMV3:
					if (idxVal != 0)
					{
						let src0 = inVec[0];
						var mask = inVec[1];
						let src1 = inVec[2];
						mask = ExtractSubVector(mask, idxVal, dag, loc, sizeInBits);
						mask = WidenSubVector(mask, false, subtarget, dag, loc, inSizeInBits);
						let shuffle = dag.GetNode(inOpcode, loc, inVecVT, src0, mask, src1);
						return ExtractSubVector(shuffle, 0, dag, loc, sizeInBits);
					}
				}
			}
		}
		// Always split vXi64 logical shifts where we're extracting the upper 32-bits
		// as this is very likely to fold into a shuffle/truncation.
		if (((inOpcode == X86ISD.VSHLI) || (inOpcode == X86ISD.VSRLI)) && (inVecVT.ScalarBits == 64) && (inVec.GetConstantOperandAPInt(1) == 32))
		{
			let ext = ExtractSubVector(inVec[0], idxVal, dag, loc, sizeInBits);
			return dag.GetNode(inOpcode, loc, type, ext, inVec[1]);
		}
		return default;
	}

	static SDValue CombineSCALARTOVECTOR(SDNode n, SelectionDAG dag, X86Subtarget subtarget)
	{
		let type = n.GetType(0);
		let src = n[0];
		SDLoc loc = n;
		// If this is a scalar to vector to v1i1 from an AND with 1, bypass the and.
		// This occurs frequently in our masked scalar intrinsic code and our
		// floating point select lowering with AVX512.
		// TODO: SimplifyDemandedBits instead?
		if ((type == MVT.v1i1) && (src.Opcode == ISD.AND) && src.HasOneUse && SDPattern.IsOneConstant(src[1]))
			return dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v1i1, src[0]);
		// Combine scalar_to_vector of an extract_vector_elt into an extract_subvec.
		if ((type == MVT.v1i1) && (src.Opcode == ISD.EXTRACT_VECTOR_ELT) && src.HasOneUse && src[0].Type.IsVector && (src[0].Type.Scalar == MVT.i1) &&
			SDPattern.IsNullConstant(src[1]))
			return dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, src[0], src[1]);
		// Reduce v2i64 to v4i32 if we don't need the upper bits or are known zero.
		// TODO: Move to DAGCombine/SimplifyDemandedBits?
		if (((type == MVT.v2i64) || (type == MVT.v2f64)) && src.HasOneUse)
		{
			SDValue IsExt64(SDValue op, bool isZeroExt)
			{
				var op;
				if (op.Type != MVT.i64)
					return default;
				int32 opc = isZeroExt ? ISD.ZERO_EXTEND : ISD.ANY_EXTEND;
				if ((op.Opcode == opc) && (op[0].ScalarBits <= 32))
					return op[0];
				let ext = isZeroExt ? LoadExtType.ZExtLoad : LoadExtType.ExtLoad;
				if (let ld = op.mNode as LoadSDNode)
				{
					if ((ld.ExtensionType == ext) && (ld.mMemoryVT.ScalarBits <= 32))
						return op;
				}
				if (isZeroExt)
				{
					let known = dag.ComputeKnownBits(op);
					if (!known.IsConstant && (known.CountMinLeadingZeros >= 32))
						return op;
				}
				return default;
			}
			let anyExt = IsExt64(SDPattern.PeekThroughOneUseBitcasts(src), false);
			if (anyExt.IsValid)
				return dag.GetBitcast(type, dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v4i32, dag.GetAnyExtOrTrunc(anyExt, loc, MVT.i32)));
			let zeroExt = IsExt64(SDPattern.PeekThroughOneUseBitcasts(src), true);
			if (zeroExt.IsValid)
			{
				return dag.GetBitcast(type, dag.GetNode(X86ISD.VZEXT_MOVL, loc, MVT.v4i32, dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v4i32,
					dag.GetZExtOrTrunc(zeroExt, loc, MVT.i32))));
			}
		}
		if (src.Opcode == ISD.BITCAST)
		{
			let srcOp = src[0];
			// Combine (v4i32 (scalar_to_vector (i32 (bitcast (float))))) to MOVD.
			if ((type == MVT.v4i32) && (srcOp.Type == MVT.f32))
				return dag.GetBitcast(type, dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v4f32, srcOp));
			// Combine (v2i64 (scalar_to_vector (i64 (bitcast (double))))) to MOVQ.
			if ((type == MVT.v2i64) && (srcOp.Type == MVT.f64))
				return dag.GetBitcast(type, dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v2f64, srcOp));
			// Combine (v2i64 (scalar_to_vector (i64 (bitcast (mmx))))) to MOVQ2DQ.
			if ((type == MVT.v2i64) && (srcOp.Type == MVT.x86mmx))
				return dag.GetNode(X86ISD.MOVQ2DQ, loc, type, srcOp);
		}
		if (type == MVT.v4i32)
		{
			SDValue halfSrc = default;
			// Combine (v4i32 (scalar_to_vector (i32 (anyext (bitcast (f16))))))
			// to remove XMM->GPR->XMM moves.
			if (SDMatch(src, m_AnyExt(m_BitCast(m_AllOf(m_SpecificVT(MVT.f16), m_Value(ref halfSrc))))))
				return dag.GetBitcast(type, dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v8f16, halfSrc));
		}
		// See if we're broadcasting the scalar value, in which case just reuse that.
		// Ensure the same SDValue from the SDNode use is being used.
		if (type.Scalar == src.Type)
		{
			for (let user in src.mNode.Users)
			{
				if ((user.mOpcode == X86ISD.VBROADCAST) && (src == user[0]))
				{
					int sizeInBits = type.Bits;
					int broadcastSizeInBits = user.GetType(0).Bits;
					if (broadcastSizeInBits == sizeInBits)
						return SDValue(user, 0);
					if (broadcastSizeInBits > sizeInBits)
						return ExtractSubVector(SDValue(user, 0), 0, dag, loc, sizeInBits);
					// TODO: Handle BroadcastSizeInBits < SizeInBits when we have test
					// coverage.
				}
			}
		}
		// Check for cases where we've ended up with a scalarized shift, typically
		// during type legalization.
		switch (src.Opcode)
		{
		case ISD.SHL, ISD.SRL, ISD.SRA:
			if (let amt = src[1].mNode as ConstantSDNode)
			{
				if (SupportedVectorShiftWithImm(type, subtarget, src.Opcode) && src.HasOneUse)
				{
					let srcVec = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, src[0]);
					int32 opc = GetTargetVShiftUniformOpcode(src.Opcode, false);
					return GetTargetVShiftByConstNode(opc, loc, type.Simple, srcVec, amt.ZExtValue, dag);
				}
			}
		case ISD.FSHL, ISD.FSHR:
			if (let amt = src[2].mNode as ConstantSDNode)
			{
				if (SupportedVectorShiftWithImm(type, subtarget, ISD.SHL) && (src[0].Opcode == ISD.EXTRACT_VECTOR_ELT) && (src[1].Opcode == ISD.EXTRACT_VECTOR_ELT) &&
					src.HasOneUse)
				{
					let amtVal = amt.APIntValue.URem((uint64)src.ScalarBits);
					let srcVec0 = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, src[0]);
					let srcVec1 = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, src[1]);
					return dag.GetNode(src.Opcode, loc, type, srcVec0, srcVec1, dag.GetConstant(amtVal, loc, type));
				}
			}
		}
		return default;
	}
}
