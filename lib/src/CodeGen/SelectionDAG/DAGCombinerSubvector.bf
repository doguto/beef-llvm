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
	/// Helper that peeks through INSERT_SUBVECTOR/CONCAT_VECTORS to find
	/// if the subvector can be sourced for free.
	SDValue GetSubVectorSrc(SDValue v, int index, EVT subVT)
	{
		if ((v.Opcode == ISD.INSERT_SUBVECTOR) && (v[1].Type == subVT) && (v.GetConstantOperandAPInt(2) == ((uint64)index)))
			return v[1];
		if ((v.Opcode == ISD.CONCAT_VECTORS) && (v[0].Type == subVT) && ((index % subVT.Count) == 0))
		{
			uint64 subIdx = (uint64)(index / subVT.Count);
			return v[(int)subIdx];
		}
		return default;
	}

	SDValue NarrowInsertExtractVectorBinOp(EVT subVT, SDValue binOp, int index, SDLoc loc, SelectionDAG dag, bool legalOperations)
	{
		let tli = dag.mTLI;
		int32 binOpcode = binOp.Opcode;
		if (!tli.IsBinOp(binOpcode) || (binOp.mNode.NumValues != 1))
			return default;
		let vecVT = binOp.Type;
		let bop0 = binOp[0];
		let bop1 = binOp[1];
		if ((vecVT != bop0.Type) || (vecVT != bop1.Type))
			return default;
		if (!tli.IsOperationLegalOrCustom(binOpcode, subVT, legalOperations))
			return default;
		let sub0 = GetSubVectorSrc(bop0, index, subVT);
		let sub1 = GetSubVectorSrc(bop1, index, subVT);
		// TODO: We could handle the case where only 1 operand is being inserted by
		//       creating an extract of the other operand, but that requires checking
		//       number of uses and/or costs.
		if (!sub0.IsValid || !sub1.IsValid)
			return default;
		// We are inserting both operands of the wide binop only to extract back
		// to the narrow vector size. Eliminate all of the insert/extract:
		// ext (binop (ins ?, X, Index), (ins ?, Y, Index)), Index --> binop X, Y
		return dag.GetNode(binOpcode, loc, subVT, sub0, sub1, binOp.mNode.mFlags);
	}

	/// If we are extracting a subvector produced by a wide binary operator try
	/// to use a narrow binary operator and/or avoid concatenation and extraction.
	SDValue NarrowExtractedVectorBinOp(EVT type, SDValue src, int index, SDLoc loc, SelectionDAG dag, bool legalOperations)
	{
		// TODO: Refactor with the caller (visitEXTRACT_SUBVECTOR), so we can share
		// some of these bailouts with other transforms.
		let v = NarrowInsertExtractVectorBinOp(type, src, index, loc, dag, legalOperations);
		if (v.IsValid)
			return v;
		// We are looking for an optionally bitcasted wide vector binary operator
		// feeding an extract subvector.
		let tli = dag.mTLI;
		let binOp = SDPattern.PeekThroughBitcasts(src);
		int32 bOpcode = binOp.Opcode;
		if (!tli.IsBinOp(bOpcode) || (binOp.mNode.NumValues != 1))
			return default;
		// Exclude the fake form of fneg (fsub -0.0, x) because that is likely to be
		// reduced to the unary fneg when it is visited, and we probably want to deal
		// with fneg in a target-specific way.
		if (bOpcode == ISD.FSUB)
		{
			let c = SDPattern.IsConstOrConstSplatFP(binOp[0], true);
			if ((c != null) && (c.APFValue.IsZero && c.APFValue.IsNegative))
				return default;
		}
		// The binop must be a vector type, so we can extract some fraction of it.
		let wideBVT = binOp.Type;
		// The optimisations below currently assume we are dealing with fixed length
		// vectors. It is possible to add support for scalable vectors, but at the
		// moment we've done no analysis to prove whether they are profitable or not.
		if (!wideBVT.IsFixedLengthVector)
			return default;
		// Bail out if this is not a proper multiple width extraction.
		int wideWidth = wideBVT.Bits;
		int narrowWidth = type.Bits;
		if ((wideWidth % narrowWidth) != 0)
			return default;
		// Bail out if we are extracting a fraction of a single operation. This can
		// occur because we potentially looked through a bitcast of the binop.
		int narrowingRatio = wideWidth / narrowWidth;
		let wideNumElts = wideBVT.Count;
		if ((wideNumElts % narrowingRatio) != 0)
			return default;
		// Bail out if the target does not support a narrower version of the binop.
		let narrowBVT = EVT.Vector(wideBVT.Scalar, wideNumElts / narrowingRatio, wideBVT.IsScalableVector);
		if (!tli.IsOperationLegalOrCustomOrPromote(bOpcode, narrowBVT, legalOperations))
			return default;
		// If extraction is cheap, we don't need to look at the binop operands
		// for concat ops. The narrow binop alone makes this transform profitable.
		// We can't just reuse the original extract index operand because we may have
		// bitcasted.
		int concatOpNum = index / type.Count;
		int extBOIdx = concatOpNum * narrowBVT.Count;
		if (tli.IsExtractSubvectorCheap(narrowBVT, wideBVT, extBOIdx) && binOp.HasOneUse && src.mNode.HasOneUse)
		{
			// extract (binop B0, B1), N --> binop (extract B0, N), (extract B1, N)
			let newExtIndex = dag.GetVectorIdxConstant((uint64)extBOIdx, loc);
			let x = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, narrowBVT, binOp[0], newExtIndex);
			let y = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, narrowBVT, binOp[1], newExtIndex);
			let narrowBinOp = dag.GetNode(bOpcode, loc, narrowBVT, x, y, binOp.mNode.mFlags);
			return dag.GetBitcast(type, narrowBinOp);
		}
		// Only handle the case where we are doubling and then halving. A larger ratio
		// may require more than two narrow binops to replace the wide binop.
		if (narrowingRatio != 2)
			return default;
		// TODO: The motivating case for this transform is an x86 AVX1 target. That
		// target has temptingly almost legal versions of bitwise logic ops in 256-bit
		// flavors, but no other 256-bit integer support. This could be extended to
		// handle any binop, but that may require fixing/adding other folds to avoid
		// codegen regressions.
		if ((bOpcode != ISD.AND) && (bOpcode != ISD.OR) && (bOpcode != ISD.XOR))
			return default;
		// We need at least one concatenation operation of a binop operand to make
		// this transform worthwhile. The concat must double the input vector sizes.
		SDValue GetSubVector(SDValue v)
		{
			if ((v.Opcode == ISD.CONCAT_VECTORS) && (v.NumOperands == 2))
				return v[concatOpNum];
			return default;
		}
		let subVecL = GetSubVector(SDPattern.PeekThroughBitcasts(binOp[0]));
		let subVecR = GetSubVector(SDPattern.PeekThroughBitcasts(binOp[1]));
		if (subVecL.IsValid || subVecR.IsValid)
		{
			// If a binop operand was not the result of a concat, we must extract a
			// half-sized operand for our new narrow binop:
			// extract (binop (concat X1, X2), (concat Y1, Y2)), N --> binop XN, YN
			// extract (binop (concat X1, X2), Y), N --> binop XN, (extract Y, IndexC)
			// extract (binop X, (concat Y1, Y2)), N --> binop (extract X, IndexC), YN
			let indexC = dag.GetVectorIdxConstant((uint64)extBOIdx, loc);
			let x = subVecL.IsValid ? dag.GetBitcast(narrowBVT, subVecL) : dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, narrowBVT, binOp[0], indexC);
			let y = subVecR.IsValid ? dag.GetBitcast(narrowBVT, subVecR) : dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, narrowBVT, binOp[1], indexC);
			let narrowBinOp = dag.GetNode(bOpcode, loc, narrowBVT, x, y);
			return dag.GetBitcast(type, narrowBinOp);
		}
		return default;
	}

	/// If we are extracting a subvector from a wide vector load, convert to a
	/// narrow load to eliminate the extraction:
	/// (extract_subvector (load wide vector)) --> (load narrow vector)
	SDValue NarrowExtractedVectorLoad(EVT type, SDValue src, int index, SDLoc loc, SelectionDAG dag)
	{
		var src;
		// TODO: Add support for big-endian. The offset calculation must be adjusted.
		if (dag.mDataLayout.mBigEndian)
			return default;
		let ld = src.mNode as LoadSDNode;
		if ((ld == null) || !SDPattern.IsNormalLoad(ld) || !ld.IsSimple)
			return default;
		// We can only create byte sized loads.
		if (!type.IsByteSized)
			return default;
		let tli = dag.mTLI;
		if (!tli.IsOperationLegalOrCustomOrPromote(ISD.LOAD, type))
			return default;
		let numElts = type.Count;
		// A fixed length vector being extracted from a scalable vector
		// may not be any *smaller* than the scalable one.
		if ((index == 0) && (numElts >= ld.GetType(0).Count))
			return default;
		// The definition of EXTRACT_SUBVECTOR states that the index must be a
		// multiple of the minimum number of elements in the result type.
		// It's fine to use TypeSize here as we know the offset will not be negative.
		let offset = type.StoreSize * (index / numElts);
		int? byteOffset = null;
		if (type.IsFixedLengthVector)
			byteOffset = offset;
		if (!tli.ShouldReduceLoadWidth(ld, ld.ExtensionType, type, byteOffset))
			return default;
		// The narrow load will be offset from the base address of the old load if
		// we are extracting from something besides index 0 (little-endian).
		// TODO: Use "BaseIndexOffset" to make this more effective.
		let newAddr = dag.GetMemBasePlusOffset(ld.BasePtr, (uint64)offset, loc);
		let mf = dag.mMF;
		let memoryType = MachineMemOperand.TypeOf(LocationSize.Precise((uint64)type.StoreSize));
		MachineMemOperand mmo = null;
		if (type.IsScalableVector)
			mmo = mf.CreateMemOperand(ld.mMMO, MachinePointerInfo.Unknown(ld.PointerInfo.mAddressSpace), memoryType);
		else
			mmo = mf.CreateMemOperand(ld.mMMO, offset, memoryType);
		let newLd = dag.GetLoad(type, loc, ld.Chain, newAddr, mmo);
		dag.MakeEquivalentMemoryOrdering(ld, newLd);
		return newLd;
	}

	/// Given  EXTRACT_SUBVECTOR(VECTOR_SHUFFLE(Op0, Op1, Mask)),
	/// try to produce  VECTOR_SHUFFLE(EXTRACT_SUBVECTOR(Op?, ?),
	///                                EXTRACT_SUBVECTOR(Op?, ?),
	///                                Mask'))
	/// iff it is legal and profitable to do so. Notably, the trimmed mask
	/// (containing only the elements that are extracted)
	/// must reference at most two subvectors.
	SDValue FoldExtractSubvectorFromShuffleVector(EVT narrowVT, SDValue src, int index, SDLoc loc, SelectionDAG dag, bool legalOperations)
	{
		var src;
		// Only deal with non-scalable vectors.
		let wideVT = src.Type;
		if (!narrowVT.IsFixedLengthVector || !wideVT.IsFixedLengthVector)
			return default;
		// The operand must be a shufflevector.
		let wideShuffleVector = src.mNode as ShuffleVectorSDNode;
		if (wideShuffleVector == null)
			return default;
		// The old shuffleneeds to go away.
		if (!wideShuffleVector.HasOneUse)
			return default;
		// And the narrow shufflevector that we'll form must be legal.
		let tli = dag.mTLI;
		if (legalOperations && !tli.IsOperationLegalOrCustom(ISD.VECTOR_SHUFFLE, narrowVT))
			return default;
		let numEltsExtracted = narrowVT.Count;
		let wideNumElts = wideVT.Count;
		let newMask = scope List<int32>();
		newMask.Reserve(numEltsExtracted);
		let demandedSubvectors = scope List<(SDValue vector, int index)>();
		// Try to decode the wide mask into narrow mask from at most two subvectors.
		for (let m in wideShuffleVector.Mask.Slice(index, numEltsExtracted))
		{
			if (m < 0)
			{
				// Does not depend on operands, does not require adjustment.
				newMask.Add(m);
				continue;
			}
			// From which operand of the shuffle does this shuffle mask element pick?
			int wideShufOpIdx = m / wideNumElts;
			// Which element of that operand is picked?
			int opEltIdx = m % wideNumElts;
			// And which NumEltsExtracted-sized subvector of that operand is that?
			int opSubvecIdx = opEltIdx / numEltsExtracted;
			// And which element within that subvector of that operand is that?
			int opEltIdxInSubvec = opEltIdx % numEltsExtracted;
			var op = wideShuffleVector[wideShufOpIdx];
			if (op.IsUndef)
			{
				// Picking from an undef operand. Let's adjust mask instead.
				newMask.Add(-1);
				continue;
			}
			var newOpIdx = demandedSubvectors.FindIndex(scope (subvector) => (subvector.vector == op) && (subvector.index == opSubvecIdx));
			if (newOpIdx < 0)
			{
				newOpIdx = demandedSubvectors.Count;
				demandedSubvectors.Add((op, opSubvecIdx));
				if (demandedSubvectors.Count > 2)
					return default;
				// We can't handle more than two subvectors.
				// How many elements into the WideVT does this subvector start?
				int index = numEltsExtracted * opSubvecIdx;
				// Bail out if the extraction isn't going to be cheap.
				if (!tli.IsExtractSubvectorCheap(narrowVT, wideVT, index))
					return default;
			}
			// Ok, but from which operand of the new shuffle will this element pick?
			int adjM = opEltIdxInSubvec + (newOpIdx * numEltsExtracted);
			newMask.Add((int32)adjM);
		}
		// Did we discover that the shuffle does not actually depend on operands?
		if (demandedSubvectors.IsEmpty)
			return dag.GetUndef(narrowVT);
		// Profitability check: only deal with extractions from the first subvector
		// unless the mask becomes an identity mask.
		if (!ShuffleVectorInst.IsIdentityMask(newMask, newMask.Count) || Algorithms.AnyOf(newMask, scope (m) => m < 0))
		{
			for (let demandedSubvector in demandedSubvectors)
			{
				if (demandedSubvector.index != 0)
					return default;
			}
		}
		// We still perform the exact same EXTRACT_SUBVECTOR,  just on different
		// operand[s]/index[es], so there is no point in checking for it's legality.
		// Do not turn a legal shuffle into an illegal one.
		if (tli.IsShuffleMaskLegal(wideShuffleVector.Mask, wideVT) && !tli.IsShuffleMaskLegal(newMask, narrowVT))
			return default;
		let newOps = scope List<SDValue>();
		for (let demandedSubvector in demandedSubvectors)
		{
			// How many elements into the WideVT does this subvector start?
			int index = numEltsExtracted * demandedSubvector.index;
			let indexC = dag.GetVectorIdxConstant((uint64)index, loc);
			newOps.Add(dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, narrowVT, demandedSubvector.vector, indexC));
		}
		// If we ended up with only one operand, pad with an undef.
		if (newOps.Count == 1)
			newOps.Add(dag.GetUndef(narrowVT));
		return dag.GetVectorShuffle(narrowVT, loc, newOps[0], newOps[1], newMask);
	}

	SDValue VisitEXTRACTSUBVECTOR(SDNode n)
	{
		let nvt = n.GetType(0);
		var v = n[0];
		let extIdx = n.GetConstantOperand(1);
		SDLoc loc = n;
		// Extract from UNDEF is UNDEF.
		if (v.IsUndef)
			return mDAG.GetUndef(nvt);
		let narrowLoad = NarrowExtractedVectorLoad(nvt, v, (int)extIdx, loc, mDAG);
		if (narrowLoad.IsValid)
			return narrowLoad;
		// Combine an extract of an extract into a single extract_subvector.
		// ext (ext X, C), 0 --> ext X, C
		if ((extIdx == 0) && (v.Opcode == ISD.EXTRACT_SUBVECTOR) && v.HasOneUse)
		{
			// The index has to be a multiple of the new result type's known minimum
			// vector length.
			if (((v.GetConstantOperand(1) % (uint64)nvt.Count) == 0) && mTLI.IsExtractSubvectorCheap(nvt, v[0].Type, (int)v.GetConstantOperand(1)) &&
				mTLI.IsOperationLegalOrCustom(ISD.EXTRACT_SUBVECTOR, nvt))
				return mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, nvt, v[0], v[1]);
		}
		// ty1 extract_vector(ty2 splat(V))) -> ty1 splat(V)
		if (v.Opcode == ISD.SPLAT_VECTOR)
		{
			if (mDAG.IsConstantValueOfAnyType(v[0]) || v.HasOneUse)
			{
				if (!mLegalOperations || mTLI.IsOperationLegal(ISD.SPLAT_VECTOR, nvt))
					return mDAG.GetSplatVector(nvt, loc, v[0]);
			}
		}
		// extract_subvector(insert_subvector(x,y,c1),c2)
		//  --> extract_subvector(y,c2-c1)
		// iff we're just extracting from the inserted subvector.
		if (v.Opcode == ISD.INSERT_SUBVECTOR)
		{
			let insSub = v[1];
			let insSubVT = insSub.Type;
			let numInsElts = insSubVT.Count;
			int insIdx = (int)v.GetConstantOperand(2);
			let numSubElts = nvt.Count;
			if (((uint64)insIdx <= extIdx) && ((extIdx + (uint64)numSubElts) <= (uint64)(insIdx + numInsElts)) &&
				mTLI.IsExtractSubvectorCheap(nvt, insSubVT, (int)(extIdx - (uint64)insIdx)) && insSubVT.IsFixedLengthVector && nvt.IsFixedLengthVector &&
				v.Type.IsFixedLengthVector)
				return mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, nvt, insSub, mDAG.GetVectorIdxConstant(extIdx - (uint64)insIdx, loc));
		}
		// Try to move vector bitcast after extract_subv by scaling extraction index:
		// extract_subv (bitcast X), Index --> bitcast (extract_subv X, Index')
		if ((v.Opcode == ISD.BITCAST) && v[0].Type.IsVector && (!mLegalOperations || mTLI.IsOperationLegal(ISD.BITCAST, nvt)))
		{
			let srcOp = v[0];
			let srcVT = srcOp.Type;
			let srcNumElts = srcVT.Count;
			let destNumElts = v.Type.Count;
			if ((srcNumElts % destNumElts) == 0)
			{
				int srcDestRatio = srcNumElts / destNumElts;
				let newExtEC = nvt.Count * srcDestRatio;
				let newExtVT = EVT.Vector(srcVT.Scalar, newExtEC, nvt.IsScalableVector);
				if (mTLI.IsOperationLegalOrCustom(ISD.EXTRACT_SUBVECTOR, newExtVT))
				{
					let newIndex = mDAG.GetVectorIdxConstant(extIdx * (uint64)srcDestRatio, loc);
					let newExtract = mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, newExtVT, v[0], newIndex);
					return mDAG.GetBitcast(nvt, newExtract);
				}
			}
			if ((destNumElts % srcNumElts) == 0)
			{
				int destSrcRatio = destNumElts / srcNumElts;
				if ((nvt.Count % destSrcRatio == 0))
				{
					let newExtEC = (nvt.Count / destSrcRatio);
					let scalarVT = srcVT.Scalar;
					if ((extIdx % (uint64)destSrcRatio) == 0)
					{
						int indexValScaled = (int)(extIdx / (uint64)destSrcRatio);
						let newExtVT = EVT.Vector(scalarVT, newExtEC, nvt.IsScalableVector);
						if (mTLI.IsOperationLegalOrCustom(ISD.EXTRACT_SUBVECTOR, newExtVT))
						{
							let newIndex = mDAG.GetVectorIdxConstant((uint64)indexValScaled, loc);
							let newExtract = mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, newExtVT, v[0], newIndex);
							return mDAG.GetBitcast(nvt, newExtract);
						}
						if ((newExtEC == 1) && mTLI.IsOperationLegalOrCustom(ISD.EXTRACT_VECTOR_ELT, scalarVT))
						{
							let newIndex = mDAG.GetVectorIdxConstant((uint64)indexValScaled, loc);
							let newExtract = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, scalarVT, v[0], newIndex);
							return mDAG.GetBitcast(nvt, newExtract);
						}
					}
				}
			}
		}
		if (v.Opcode == ISD.CONCAT_VECTORS)
		{
			let extNumElts = nvt.Count;
			let concatSrcVT = v[0].Type;
			let concatSrcNumElts = concatSrcVT.Count;
			int concatOpIdx = (int)(extIdx / (uint64)concatSrcNumElts);
			// If the concatenated source types match this extract, it's a direct
			// simplification:
			// extract_subvec (concat V1, V2, ...), i --> Vi
			if (nvt.Count == concatSrcVT.Count)
				return v[concatOpIdx];
			// If the concatenated source vectors are a multiple length of this extract,
			// then extract a fraction of one of those source vectors directly from a
			// concat operand. Example:
			//   v2i8 extract_subvec (v16i8 concat (v8i8 X), (v8i8 Y), 14 -->
			//   v2i8 extract_subvec v8i8 Y, 6
			if (nvt.IsFixedLengthVector && concatSrcVT.IsFixedLengthVector && ((concatSrcNumElts % extNumElts) == 0))
			{
				int newExtIdx = (int)(extIdx - (uint64)(concatOpIdx * concatSrcNumElts));
				let newIndexC = mDAG.GetVectorIdxConstant((uint64)newExtIdx, loc);
				return mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, nvt, v[concatOpIdx], newIndexC);
			}
		}
		let shuffle = FoldExtractSubvectorFromShuffleVector(nvt, v, (int)extIdx, loc, mDAG, mLegalOperations);
		if (shuffle.IsValid)
			return shuffle;
		let narrowBOp = NarrowExtractedVectorBinOp(nvt, v, (int)extIdx, loc, mDAG, mLegalOperations);
		if (narrowBOp.IsValid)
			return narrowBOp;
		v = SDPattern.PeekThroughBitcasts(v);
		// If the input is a build vector. Try to make a smaller build vector.
		if (v.Opcode == ISD.BUILD_VECTOR)
		{
			let inVT = v.Type;
			int extractSize = nvt.Bits;
			int eltSize = inVT.ScalarBits;
			// Only do this if we won't split any elements.
			if ((extractSize % eltSize) == 0)
			{
				int numElems = extractSize / eltSize;
				let eltVT = inVT.Scalar;
				let extractVT = (numElems == 1) ? eltVT : EVT.Vector(eltVT, numElems);
				if (((mLevel < CombineLevel.AfterLegalizeDAG) || ((numElems == 1) || mTLI.IsOperationLegal(ISD.BUILD_VECTOR, extractVT))) &&
					(!mLegalTypes || mTLI.IsTypeLegal(extractVT)))
				{
					int idxVal = (int)((extIdx * (uint64)nvt.ScalarBits) / (uint64)eltSize);
					if (numElems == 1)
					{
						var src = v.mNode[idxVal];
						if (eltVT != src.Type)
							src = mDAG.GetNode(ISD.TRUNCATE, loc, eltVT, src);
						return mDAG.GetBitcast(nvt, src);
					}
					// Extract the pieces from the original build_vector.
					let buildVec = mDAG.GetBuildVector(extractVT, loc, scope List<SDValue>(v.mNode.Operands.Skip(idxVal))..Resize(numElems));
					return mDAG.GetBitcast(nvt, buildVec);
				}
			}
		}
		if (v.Opcode == ISD.INSERT_SUBVECTOR)
		{
			// Handle only simple case where vector being inserted and vector
			// being extracted are of same size.
			let smallVT = v[1].Type;
			if (nvt.BitsEQ(smallVT))
			{
				// Combine:
				//    (extract_subvec (insert_subvec V1, V2, InsIdx), ExtIdx)
				// Into:
				//    indices are equal or bit offsets are equal => V1
				//    otherwise => (extract_subvec V1, ExtIdx)
				let insIdx = v.GetConstantOperand(2);
				if ((insIdx * (uint64)smallVT.ScalarBits) == (extIdx * (uint64)nvt.ScalarBits))
				{
					if (!mLegalOperations || mTLI.IsOperationLegal(ISD.BITCAST, nvt))
						return mDAG.GetBitcast(nvt, v[1]);
				}
				else
					return mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, nvt, mDAG.GetBitcast(n[0].Type, v[0]), n[1]);
			}
		}
		// If only EXTRACT_SUBVECTOR nodes use the source vector we can
		// simplify it based on the (valid) extractions.
		if (!v.Type.IsScalableVector && Algorithms.AllOf(v.mNode.Users, scope (use) => (use.mOpcode == ISD.EXTRACT_SUBVECTOR) && (use[0] == v)))
		{
			let numElts = v.Type.Count;
			var demandedElts = APInt.Zero(numElts);
			for (let user in v.mNode.Users)
			{
				int extIdx = (int)user.GetConstantOperand(1);
				let numSubElts = user.GetType(0).Count;
				demandedElts.SetBits(extIdx, extIdx + numSubElts);
			}
			if (SimplifyDemandedVectorElts(v, demandedElts, true))
			{
				// We simplified the vector operand of this extract subvector. If this
				// extract is not dead, visit it again so it is folded properly.
				if (n.mOpcode != ISD.DELETED_NODE)
					AddToWorklist(n);
				return SDValue(n, 0);
			}
		}
		else
		{
			if (SimplifyDemandedVectorElts(SDValue(n, 0)))
				return SDValue(n, 0);
		}
		return default;
	}
}
