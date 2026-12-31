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
	/// Simplify (build_vec (ext )) to (bitcast (build_vec ))
	SDValue ReduceBuildVecExtToExtBuildVec(SDNode n)
	{
		// We perform this optimization post type-legalization because
		// the type-legalizer often scalarizes integer-promoted vectors.
		// Performing this optimization before may create bit-casts which
		// will be type-legalized to complex code sequences.
		// We perform this optimization only before the operation legalizer because we
		// may introduce illegal operations.
		if ((mLevel != CombineLevel.AfterLegalizeVectorOps) && (mLevel != CombineLevel.AfterLegalizeTypes))
			return default;
		let numInScalars = n.NumOperands;
		SDLoc loc = n;
		let type = n.GetType(0);
		// Check to see if this is a BUILD_VECTOR of a bunch of values
		// which come from any_extend or zero_extend nodes. If so, we can create
		// a new BUILD_VECTOR using bit-casts which may enable other BUILD_VECTOR
		// optimizations. We do not handle sign-extend because we can't fill the sign
		// using shuffles.
		EVT sourceType = MVT.Other;
		var allAnyExt = true;
		for (int i = 0; i != numInScalars; i++)
		{
			let inValue = n[i];
			// Ignore undef inputs.
			if (inValue.IsUndef)
				continue;
			let anyExt = inValue.Opcode == ISD.ANY_EXTEND;
			let zeroExt = inValue.Opcode == ISD.ZERO_EXTEND;
			// Abort if the element is not an extension.
			if (!zeroExt && !anyExt)
			{
				sourceType = MVT.Other;
				break;
			}
			// The input is a ZeroExt or AnyExt. Check the original type.
			let inTy = inValue[0].Type;
			// Check that all of the widened source types are the same.
			if (sourceType == MVT.Other)
				sourceType = inTy;
			else if (inTy != sourceType)
			{
				// Multiple income types. Abort.
				sourceType = MVT.Other;
				break;
			}
			// Check if all of the extends are ANY_EXTENDs.
			allAnyExt &= anyExt;
		}
		// In order to have valid types, all of the inputs must be extended from the
		// same source type and all of the inputs must be any or zero extend.
		// Scalar sizes must be a power of two.
		let outScalarTy = type.Scalar;
		let validTypes = (sourceType != MVT.Other) && MathExtras.IsPowerOf2((uint64)outScalarTy.Bits) && MathExtras.IsPowerOf2((uint64)sourceType.Bits);
		// Create a new simpler BUILD_VECTOR sequence which other optimizations can
		// turn into a single shuffle instruction.
		if (!validTypes)
			return default;
		// If we already have a splat buildvector, then don't fold it if it means
		// introducing zeros.
		if (!allAnyExt && mDAG.IsSplatValue(SDValue(n, 0), true))
			return default;
		let isLE = !mDAG.mDataLayout.mBigEndian;
		int elemRatio = outScalarTy.Bits / sourceType.Bits;
		let filler = allAnyExt ? mDAG.GetUndef(sourceType) : mDAG.GetConstant(0, loc, sourceType);
		int newBVElems = elemRatio * type.Count;
		let ops = scope List<SDValue>()..Resize(newBVElems, filler);
		// Populate the new build_vector
		let e = n.NumOperands;
		for (int i = 0; i != e; i++)
		{
			let cast = n[i];
			SDValue inValue = default;
			if (cast.IsUndef)
				inValue = mDAG.GetUndef(sourceType);
			else
				inValue = cast.mNode[0];
			int index = isLE ? (i * elemRatio) : ((i * elemRatio) + (elemRatio - 1));
			ops[index] = inValue;
		}
		// The type of the new BUILD_VECTOR node.
		let vecVT = EVT.Vector(sourceType, newBVElems, type.IsScalableVector);
		// Check if the new vector type is legal.
		if (!IsTypeLegal(vecVT) || (!mTLI.IsOperationLegal(ISD.BUILD_VECTOR, vecVT) && mTLI.IsOperationLegal(ISD.BUILD_VECTOR, type)))
			return default;
		// Make the new BUILD_VECTOR.
		let bv = mDAG.GetBuildVector(vecVT, loc, ops);
		// The new BUILD_VECTOR node has the potential to be further optimized.
		AddToWorklist(bv.mNode);
		// Bitcast to the desired type.
		return mDAG.GetBitcast(type, bv);
	}

	/// Simplify (build_vec (trunc $1)
	///                     (trunc (srl $1 half-width))
	///                     (trunc (srl $1 (2 * half-width))))
	/// to (bitcast $1)
	SDValue ReduceBuildVecTruncToBitCast(SDNode n)
	{
		let type = n.GetType(0);
		// Don't run this before LegalizeTypes if VT is legal.
		// Targets may have other preferences.
		if ((mLevel < CombineLevel.AfterLegalizeTypes) && mTLI.IsTypeLegal(type))
			return default;
		// Only for little endian
		if (mDAG.mDataLayout.mBigEndian)
			return default;
		let outScalarTy = type.Scalar;
		let scalarTypeBitsize = (uint64)outScalarTy.Bits;
		// Only for power of two types to be sure that bitcast works well
		if (!MathExtras.IsPowerOf2(scalarTypeBitsize))
			return default;
		let numInScalars = n.NumOperands;
		// Look through bitcasts
		SDValue PeekThroughBitcast(SDValue op)
		{
			if (op.Opcode == ISD.BITCAST)
				return op[0];
			return op;
		}
		// The source value where all the parts are extracted.
		SDValue src = default;
		for (int i = 0; i != numInScalars; i++)
		{
			var inValue = PeekThroughBitcast(n[i]);
			// Ignore undef inputs.
			if (inValue.IsUndef)
				continue;
			if (inValue.Opcode != ISD.TRUNCATE)
				return default;
			inValue = PeekThroughBitcast(inValue[0]);
			if (inValue.Opcode != ISD.SRL)
			{
				// For now only build_vec without shuffling, handle shifts here in the
				// future.
				if (i != 0)
					return default;
				src = inValue;
			}
			else
			{
				// In is SRL
				let part = PeekThroughBitcast(inValue[0]);
				if (!src.IsValid)
					src = part;
				else if (src != part)
				{
					// Vector parts do not stem from the same variable
					return default;
				}
				let shiftAmtVal = inValue[1];
				if (!(shiftAmtVal.mNode is ConstantSDNode))
					return default;
				let shiftAmt = inValue.GetConstantOperand(1);
				// The extracted value is not extracted at the right position
				if (shiftAmt != ((uint64)i * (uint64)scalarTypeBitsize))
					return default;
			}
		}
		// Only cast if the size is the same
		if (!src.IsValid || (src.Type.Bits != type.Bits))
			return default;
		return mDAG.GetBitcast(type, src);
	}

	SDValue CreateBuildVecShuffle(SDLoc loc, SDNode n, Span<int32> vectorMask, SDValue vecIn1, SDValue vecIn2, int leftIdx, bool didSplitVec)
	{
		var vecIn1;
		var vecIn2;
		let type = n.GetType(0);
		var inVT1 = vecIn1.Type;
		let inVT2 = (vecIn2.mNode != null) ? vecIn2.Type : inVT1;
		let numElems = type.Count;
		var shuffleNumElems = numElems;
		// If we artificially split a vector in two already, then the offsets in the
		// operands will all be based off of VecIn1, even those in VecIn2.
		int vec2Offset = didSplitVec ? 0 : inVT1.Count;
		let vtSize = (uint64)type.Bits;
		let inVT1Size = (uint64)inVT1.Bits;
		let inVT2Size = (uint64)inVT2.Bits;
		// We can't generate a shuffle node with mismatched input and output types.
		// Try to make the types match the type of the output.
		if ((inVT1 != type) || (inVT2 != type))
		{
			if (((vtSize % inVT1Size) == 0) && (inVT1 == inVT2))
			{
				// If the output vector length is a multiple of both input lengths,
				// we can concatenate them and pad the rest with undefs.
				int numConcats = (int)(vtSize / inVT1Size);
				let concatOps = scope List<SDValue>()..Resize(numConcats, mDAG.GetUndef(inVT1));
				concatOps[0] = vecIn1;
				concatOps[1] = vecIn2.IsValid ? vecIn2 : mDAG.GetUndef(inVT1);
				vecIn1 = mDAG.GetNode(ISD.CONCAT_VECTORS, loc, type, concatOps);
				vecIn2 = default;
			}
			else if (inVT1Size == (vtSize * 2))
			{
				if (!mTLI.IsExtractSubvectorCheap(type, inVT1, numElems))
					return default;
				if (vecIn2.mNode == null)
				{
					// If we only have one input vector, and it's twice the size of the
					// output, split it in two.
					vecIn2 = mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, vecIn1, mDAG.GetVectorIdxConstant((uint64)numElems, loc));
					vecIn1 = mDAG.GetExtractSubvector(loc, type, vecIn1, 0);
					// Since we now have shorter input vectors, adjust the offset of the
					// second vector's start.
					vec2Offset = numElems;
				}
				else
				{
					// VecIn1 is wider than the output, and we have another, possibly
					// smaller input. Pad the smaller input with undefs, shuffle at the
					// input vector width, and extract the output.
					// The shuffle type is different than VT, so check legality again.
					if (mLegalOperations && !mTLI.IsOperationLegal(ISD.VECTOR_SHUFFLE, inVT1))
						return default;
					// Legalizing INSERT_SUBVECTOR is tricky - you basically have to
					// lower it back into a BUILD_VECTOR. So if the inserted type is
					// illegal, don't even try.
					if (inVT1 != inVT2)
					{
						if (!mTLI.IsTypeLegal(inVT2))
							return default;
						vecIn2 = mDAG.GetInsertSubvector(loc, mDAG.GetUndef(inVT1), vecIn2, 0);
					}
					shuffleNumElems = numElems * 2;
				}
			}
			else if (((inVT2Size * 2) == vtSize) && (inVT1Size == vtSize))
			{
				let concatOps = scope List<SDValue>()..Resize(2, mDAG.GetUndef(inVT2));
				concatOps[0] = vecIn2;
				vecIn2 = mDAG.GetNode(ISD.CONCAT_VECTORS, loc, type, concatOps);
			}
			else if (((inVT1Size / vtSize) > 1) && ((inVT1Size % vtSize) == 0))
			{
				if (!mTLI.IsExtractSubvectorCheap(type, inVT1, numElems) || !mTLI.IsTypeLegal(inVT1) || !mTLI.IsTypeLegal(inVT2))
					return default;
				// If dest vector has less than two elements, then use shuffle and extract
				// from larger regs will cost even more.
				if ((type.Count <= 2) || (vecIn2.mNode == null))
					return default;
				// VecIn1 is wider than the output, and we have another, possibly
				// smaller input. Pad the smaller input with undefs, shuffle at the
				// input vector width, and extract the output.
				// The shuffle type is different than VT, so check legality again.
				if (mLegalOperations && !mTLI.IsOperationLegal(ISD.VECTOR_SHUFFLE, inVT1))
					return default;
				if (inVT1 != inVT2)
					vecIn2 = mDAG.GetInsertSubvector(loc, mDAG.GetUndef(inVT1), vecIn2, 0);
				shuffleNumElems = (int)((inVT1Size / vtSize) * (uint64)numElems);
			}
			else
			{
				// TODO: Support cases where the length mismatch isn't exactly by a
				// factor of 2.
				// TODO: Move this check upwards, so that if we have bad type
				// mismatches, we don't create any DAG nodes.
				return default;
			}
		}
		// Initialize mask to undef.
		let mask = scope List<int32>()..Resize(shuffleNumElems, -1);
		// Only need to run up to the number of elements actually used, not the
		// total number of elements in the shuffle - if we are shuffling a wider
		// vector, the high lanes should be set to undef.
		for (int i = 0; i != numElems; i++)
		{
			if (vectorMask[i] <= 0)
				continue;
			int extIndex = (int)n[i].GetConstantOperand(1);
			if (vectorMask[i] == leftIdx)
				mask[i] = (int32)extIndex;
			else if (vectorMask[i] == (leftIdx + 1))
				mask[i] = (int32)(vec2Offset + extIndex);
		}
		// The type the input vectors may have changed above.
		inVT1 = vecIn1.Type;
		// If we already have a VecIn2, it should have the same type as VecIn1.
		// If we don't, get an undef/zero vector of the appropriate type.
		vecIn2 = (vecIn2.mNode != null) ? vecIn2 : mDAG.GetUndef(inVT1);
		var shuffle = mDAG.GetVectorShuffle(inVT1, loc, vecIn1, vecIn2, mask);
		if (shuffleNumElems > numElems)
			shuffle = mDAG.GetExtractSubvector(loc, type, shuffle, 0);
		return shuffle;
	}

	SDValue ReduceBuildVecToShuffleWithZero(SDNode bv, SelectionDAG dag)
	{
		// First, determine where the build vector is not undef.
		// TODO: We could extend this to handle zero elements as well as undefs.
		let numBVOps = bv.NumOperands;
		int zextElt = -1;
		for (int i = 0; i != numBVOps; i++)
		{
			let op = bv[i];
			if (op.IsUndef)
				continue;
			if (zextElt == -1)
				zextElt = i;
			else
				return default;
		}
		// Bail out if there's no non-undef element.
		if (zextElt == -1)
			return default;
		// The build vector contains some number of undef elements and exactly
		// one other element. That other element must be a zero-extended scalar
		// extracted from a vector at a constant index to turn this into a shuffle.
		// Also, require that the build vector does not implicitly truncate/extend
		// its elements.
		// TODO: This could be enhanced to allow ANY_EXTEND as well as ZERO_EXTEND.
		let type = bv.GetType(0);
		let zext = bv[zextElt];
		if ((zext.Opcode != ISD.ZERO_EXTEND) || !zext.HasOneUse || (zext[0].Opcode != ISD.EXTRACT_VECTOR_ELT) || !(zext[0][1].mNode is ConstantSDNode) ||
			(zext.Bits != type.ScalarBits))
			return default;
		// The zero-extend must be a multiple of the source size, and we must be
		// building a vector of the same size as the source of the extract element.
		let extract = zext[0];
		int destSize = zext.Bits;
		int srcSize = extract.Bits;
		if (((destSize % srcSize) != 0) || (extract[0].Bits != type.Bits))
			return default;
		// Create a shuffle mask that will combine the extracted element with zeros
		// and undefs.
		int zextRatio = destSize / srcSize;
		int numMaskElts = numBVOps * zextRatio;
		let shufMask = scope List<int32>()..Resize(numMaskElts, -1);
		for (int i = 0; i != numMaskElts; i++)
		{
			if ((i / zextRatio) == zextElt)
			{
				// The low bits of the (potentially translated) extracted element map to
				// the source vector. The high bits map to zero. We will use a zero vector
				// as the 2nd source operand of the shuffle, so use the 1st element of
				// that vector (mask value is number-of-elements) for the high bits.
				int low = dag.mDataLayout.mBigEndian ? (zextRatio - 1) : 0;
				shufMask[i] = (int32)(((i % zextRatio) == low) ? (int)extract.GetConstantOperand(1) : numMaskElts);
			}
			// Undef elements of the build vector remain undef because we initialize
			// the shuffle mask with -1.
		}
		// buildvec undef, ..., (zext (extractelt V, IndexC)), undef... -->
		// bitcast (shuffle V, ZeroVec, VectorMask)
		SDLoc loc = bv;
		let vecVT = extract[0].Type;
		let zeroVec = dag.GetConstant(0, loc, vecVT);
		let tli = dag.mTLI;
		let shuf = tli.BuildLegalVectorShuffle(vecVT, loc, extract[0], zeroVec, shufMask, dag);
		if (!shuf.IsValid)
			return default;
		return dag.GetBitcast(type, shuf);
	}

	/// Check to see if this is a BUILD_VECTOR of a bunch of EXTRACT_VECTOR_ELT
	/// operations. If the types of the vectors we're extracting from allow it,
	/// turn this into a vector_shuffle node.
	SDValue ReduceBuildVecToShuffle(SDNode n)
	{
		SDLoc loc = n;
		let type = n.GetType(0);
		// Only type-legal BUILD_VECTOR nodes are converted to shuffle nodes.
		if (!IsTypeLegal(type))
			return default;
		let v = ReduceBuildVecToShuffleWithZero(n, mDAG);
		if (v.IsValid)
			return v;
		// May only combine to shuffle after legalize if shuffle is legal.
		if (mLegalOperations && !mTLI.IsOperationLegal(ISD.VECTOR_SHUFFLE, type))
			return default;
		var usesZeroVector = false;
		let numElems = n.NumOperands;
		// Record, for each element of the newly built vector, which input vector
		// that element comes from. -1 stands for undef, 0 for the zero vector,
		// and positive values for the input vectors.
		// VectorMask maps each element to its vector number, and VecIn maps vector
		// numbers to their initial SDValues.
		let vectorMask = scope List<int32>()..Resize(numElems, -1);
		let vecIn = scope List<SDValue>();
		vecIn.Add(SDValue());
		// If we have a single extract_element with a constant index, track the index
		// value.
		int oneConstExtractIndex = ~0;
		// Count the number of extract_vector_elt sources (i.e. non-constant or undef)
		int numExtracts = 0;
		for (int i = 0; i != numElems; i++)
		{
			let op = n[i];
			if (op.IsUndef)
				continue;
			// See if we can use a blend with a zero vector.
			// TODO: Should we generalize this to a blend with an arbitrary constant
			// vector?
			if (SDPattern.IsNullConstant(op) || SDPattern.IsNullFPConstant(op))
			{
				usesZeroVector = true;
				vectorMask[i] = 0;
				continue;
			}
			// Not an undef or zero. If the input is something other than an
			// EXTRACT_VECTOR_ELT with an in-range constant index, bail out.
			if (op.Opcode != ISD.EXTRACT_VECTOR_ELT)
				return default;
			let extractedFromVec = op[0];
			if (extractedFromVec.Type.IsScalableVector)
				return default;
			let extractIdx = op[1].mNode as ConstantSDNode;
			if (extractIdx == null)
				return default;
			if (extractIdx.AsAPIntValue.UGe((uint64)extractedFromVec.Type.Count))
				return default;
			// All inputs must have the same element type as the output.
			if (type.Scalar != extractedFromVec.Type.Scalar)
				return default;
			oneConstExtractIndex = (int)extractIdx.ZExtValue;
			numExtracts++;
			// Have we seen this input vector before?
			// The vectors are expected to be tiny (usually 1 or 2 elements), so using
			// a map back from SDValues to numbers isn't worth it.
			int idx = vecIn.IndexOf(extractedFromVec);
			if (idx == -1)
			{
				// A new source vector?
				idx = vecIn.Count;
				vecIn.Add(extractedFromVec);
			}
			vectorMask[i] = (int32)idx;
		}
		// If we didn't find at least one input vector, bail out.
		if (vecIn.Count < 2)
			return default;
		// If all the Operands of BUILD_VECTOR extract from same
		// vector, then split the vector efficiently based on the maximum
		// vector access index and adjust the VectorMask and
		// VecIn accordingly.
		var didSplitVec = false;
		if (vecIn.Count == 2)
		{
			// If we only found a single constant indexed extract_vector_elt feeding the
			// build_vector, do not produce a more complicated shuffle if the extract is
			// cheap with other constant/undef elements. Skip broadcast patterns with
			// multiple uses in the build_vector.
			// TODO: This should be more aggressive about skipping the shuffle
			// formation, particularly if VecIn[1].hasOneUse(), and regardless of the
			// index.
			if ((numExtracts == 1) && mTLI.IsOperationLegalOrCustom(ISD.EXTRACT_VECTOR_ELT, type) && mTLI.IsTypeLegal(type.Scalar) &&
				mTLI.IsExtractVecEltCheap(type, oneConstExtractIndex))
				return default;
			int maxIndex = 0;
			int nearestPow2 = 0;
			let vec = vecIn.Back;
			let inVT = vec.Type;
			let indexVec = scope List<int32>()..Resize(numElems, 0);
			for (int i < numElems)
			{
				if (vectorMask[i] <= 0)
					continue;
				int index = (int)n[i].GetConstantOperand(1);
				indexVec[i] = (int32)index;
				maxIndex = Math.Max(maxIndex, index);
			}
			nearestPow2 = MathExtras.PowerOf2Ceil(maxIndex);
			if (inVT.IsSimple && (nearestPow2 > 2) && (maxIndex < nearestPow2) && ((numElems * 2) < nearestPow2))
			{
				int splitSize = nearestPow2 / 2;
				let splitVT = EVT.Vector(inVT.Scalar, splitSize);
				if (mTLI.IsTypeLegal(splitVT) && ((splitSize + splitVT.Count) <= inVT.Count))
				{
					let vecIn2 = mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, splitVT, vec, mDAG.GetVectorIdxConstant((uint64)splitSize, loc));
					let vecIn1 = mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, splitVT, vec, mDAG.GetVectorIdxConstant(0, loc));
					vecIn.PopBack();
					vecIn.Add(vecIn1);
					vecIn.Add(vecIn2);
					didSplitVec = true;
					for (int i < numElems)
					{
						if (vectorMask[i] <= 0)
							continue;
						vectorMask[i] = (indexVec[i] < splitSize) ? 1 : 2;
					}
				}
			}
		}
		// Sort input vectors by decreasing vector element count,
		// while preserving the relative order of equally-sized vectors.
		// Note that we keep the first "implicit zero vector as-is.
		let sortedVecIn = scope List<SDValue>(vecIn);
		sortedVecIn.PopFront();
		Algorithms.StableSort<SDValue>(sortedVecIn, scope (a, b) => a.Type.Count > b.Type.Count);
		sortedVecIn.Insert(0, vecIn[0]);
		// We now also need to rebuild the VectorMask, because it referenced element
		// order in VecIn, and we just sorted them.
		for (var sourceVectorIndex in ref vectorMask)
		{
			if (sourceVectorIndex <= 0)
				continue;
			int idx = sortedVecIn.IndexOf(vecIn[sourceVectorIndex]);
			sourceVectorIndex = (int32)idx;
		}
		vecIn..Clear().AddRange(sortedVecIn);
		// TODO: Should this fire if some of the input vectors has illegal type (like
		// it does now), or should we let legalization run its course first?
		// Shuffle phase:
		// Take pairs of vectors, and shuffle them so that the result has elements
		// from these vectors in the correct places.
		// For example, given:
		// t10: i32 = extract_vector_elt t1, Constant:i64<0>
		// t11: i32 = extract_vector_elt t2, Constant:i64<0>
		// t12: i32 = extract_vector_elt t3, Constant:i64<0>
		// t13: i32 = extract_vector_elt t1, Constant:i64<1>
		// t14: v4i32 = BUILD_VECTOR t10, t11, t12, t13
		// We will generate:
		// t20: v4i32 = vector_shuffle<0,4,u,1> t1, t2
		// t21: v4i32 = vector_shuffle<u,u,0,u> t3, undef
		let shuffles = scope List<SDValue>();
		int len = vecIn.Count / 2;
		for (int inValue = 0; inValue < len; inValue++)
		{
			int leftIdx = (2 * inValue) + 1;
			let vecLeft = vecIn[leftIdx];
			let vecRight = ((leftIdx + 1) < vecIn.Count) ? vecIn[leftIdx + 1] : SDValue();
			let shuffle = CreateBuildVecShuffle(loc, n, vectorMask, vecLeft, vecRight, leftIdx, didSplitVec);
			if (shuffle.IsValid)
				shuffles.Add(shuffle);
			else
				return default;
		}
		// If we need the zero vector as an "ingredient" in the blend tree, add it
		// to the list of shuffles.
		if (usesZeroVector)
			shuffles.Add(type.IsInteger ? mDAG.GetConstant(0, loc, type) : mDAG.GetConstantFP(0.0, loc, type));
		// If we only have one shuffle, we're done.
		if (shuffles.Count == 1)
			return shuffles[0];
		// Update the vector mask to point to the post-shuffle vectors.
		for (var vec in ref vectorMask)
		{
			if (vec == 0)
				vec = (int32)(shuffles.Count - 1);
			else
				vec = (vec - 1) / 2;
		}
		// More than one shuffle. Generate a binary tree of blends, e.g. if from
		// the previous step we got the set of shuffles t10, t11, t12, t13, we will
		// generate:
		// t10: v8i32 = vector_shuffle<0,8,u,u,u,u,u,u> t1, t2
		// t11: v8i32 = vector_shuffle<u,u,0,8,u,u,u,u> t3, t4
		// t12: v8i32 = vector_shuffle<u,u,u,u,0,8,u,u> t5, t6
		// t13: v8i32 = vector_shuffle<u,u,u,u,u,u,0,8> t7, t8
		// t20: v8i32 = vector_shuffle<0,1,10,11,u,u,u,u> t10, t11
		// t21: v8i32 = vector_shuffle<u,u,u,u,4,5,14,15> t12, t13
		// t30: v8i32 = vector_shuffle<0,1,2,3,12,13,14,15> t20, t21
		// Make sure the initial size of the shuffle list is even.
		if ((shuffles.Count % 2) != 0)
			shuffles.Add(mDAG.GetUndef(type));
		for (var curSize = shuffles.Count; curSize > 1; curSize /= 2)
		{
			if ((curSize % 2) != 0)
			{
				shuffles[curSize] = mDAG.GetUndef(type);
				curSize++;
			}
			int len = curSize / 2;
			for (int inValue = 0; inValue < len; inValue++)
			{
				int left = 2 * inValue;
				int right = (2 * inValue) + 1;
				let mask = scope List<int32>()..Resize(numElems, -1);
				var l = shuffles[left];
				Span<int32> lMask = default;
				let isLeftShuffle = (l.Opcode == ISD.VECTOR_SHUFFLE) && l.UseEmpty && l[1].IsUndef && (l[0].Type == l.Type);
				if (isLeftShuffle)
				{
					lMask = ((ShuffleVectorSDNode)l.mNode).Mask;
					l = l[0];
				}
				var r = shuffles[right];
				Span<int32> rMask = default;
				let isRightShuffle = (r.Opcode == ISD.VECTOR_SHUFFLE) && r.UseEmpty && r[1].IsUndef && (r[0].Type == r.Type);
				if (isRightShuffle)
				{
					rMask = ((ShuffleVectorSDNode)r.mNode).Mask;
					r = r[0];
				}
				for (int i = 0; i != numElems; i++)
				{
					if (vectorMask[i] == left)
					{
						mask[i] = (int32)i;
						if (isLeftShuffle)
							mask[i] = (int32)lMask[i];
						vectorMask[i] = (int32)inValue;
					}
					else if (vectorMask[i] == right)
					{
						mask[i] = (int32)(i + numElems);
						if (isRightShuffle)
							mask[i] = (int32)(rMask[i] + numElems);
						vectorMask[i] = (int32)inValue;
					}
				}
				shuffles[inValue] = mDAG.GetVectorShuffle(type, loc, l, r, mask);
			}
		}
		return shuffles[0];
	}

	/// Try to turn a build vector of zero extends of extract vector elts into a
	/// a vector zero extend and possibly an extract subvector.
	/// TODO: Support sign extend?
	/// TODO: Allow undef elements?
	SDValue ConvertBuildVecZextToZext(SDNode n)
	{
		if (mLegalOperations)
			return default;
		let type = n.GetType(0);
		var foundZeroExtend = false;
		let op0 = n[0];
		int64 CheckElem(SDValue op)
		{
			int32 opc = op.Opcode;
			foundZeroExtend |= opc == ISD.ZERO_EXTEND;
			if (((opc == ISD.ZERO_EXTEND) || (opc == ISD.ANY_EXTEND)) && (op[0].Opcode == ISD.EXTRACT_VECTOR_ELT) && (op0[0][0] == op[0][0]))
			{
				if (let c = op[0][1].mNode as ConstantSDNode)
					return (int64)c.ZExtValue;
			}
			return -1;
		}
		// Make sure the first element matches
		// (zext (extract_vector_elt X, C))
		// Offset must be a constant multiple of the
		// known-minimum vector length of the result type.
		let offset = CheckElem(op0);
		if ((offset < 0) || ((offset % type.Count) != 0))
			return default;
		let numElems = n.NumOperands;
		var inValue = op0[0][0];
		let inSVT = inValue.Type.Scalar;
		let inVT = EVT.Vector(inSVT, numElems);
		// Don't create an illegal input type after type legalization.
		if (mLegalTypes && !mTLI.IsTypeLegal(inVT))
			return default;
		// Ensure all the elements come from the same vector and are adjacent.
		for (int i = 1; i != numElems; i++)
		{
			if ((offset + i) != CheckElem(n[i]))
				return default;
		}
		SDLoc loc = n;
		inValue = mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, inVT, inValue, op0[0][1]);
		return mDAG.GetNode(foundZeroExtend ? ISD.ZERO_EXTEND : ISD.ANY_EXTEND, loc, type, inValue);
	}

	/// If this is a very simple BUILD_VECTOR with first element being a ZERO_EXTEND,
	/// and all other elements being constant zero's, granularize the BUILD_VECTOR's
	/// element width, absorbing the ZERO_EXTEND, turning it into a constant zero op.
	/// This patten can appear during legalization.
	/// NOTE: This can be generalized to allow more than a single
	///       non-constant-zero op, UNDEF's, and to be KnownBits-based,
	SDValue ConvertBuildVecZextToBuildVecWithZeros(SDNode n)
	{
		// Don't run this after legalization. Targets may have other preferences.
		if (mLevel >= CombineLevel.AfterLegalizeDAG)
			return default;
		// FIXME: support big-endian.
		if (mDAG.mDataLayout.mBigEndian)
			return default;
		let type = n.GetType(0);
		let opVT = n[0].Type;
		let opIntVT = EVT.Integer(opVT.Bits);
		if (!mTLI.IsTypeLegal(opIntVT) || (mLegalOperations && !mTLI.IsOperationLegalOrCustom(ISD.BITCAST, opIntVT)))
			return default;
		int eltBitwidth = type.ScalarBits;
		// NOTE: the actual width of operands may be wider than that!
		// Analyze all operands of this BUILD_VECTOR. What is the largest number of
		// active bits they all have? We'll want to truncate them all to that width.
		int activeBits = 0;
		var knownZeroOps = APInt(type.Count, 0);
		for (int i < n.NumOperands)
		{
			var op = n[i];
			// FIXME: support UNDEF elements?
			if (let cst = op.mNode as ConstantSDNode)
			{
				let opActiveBits = cst.APIntValue.Trunc(eltBitwidth).ActiveBits;
				if (opActiveBits == 0)
				{
					knownZeroOps.SetBit(i);
					continue;
				}
				// Profitability check: don't allow non-zero constant operands.
				return default;
			}
			// Profitability check: there must only be a single non-zero operand,
			// and it must be the first operand of the BUILD_VECTOR.
			if (i != 0)
				return default;
			// The operand must be a zero-extension itself.
			// FIXME: this could be generalized to known leading zeros check.
			if (op.Opcode != ISD.ZERO_EXTEND)
				return default;
			int currActiveBits = op[0].Bits;
			activeBits = currActiveBits;
			// We want to at least halve the element size.
			if ((2 * activeBits) > eltBitwidth)
				return default;
		}
		// This BUILD_VECTOR must have at least one non-constant-zero operand.
		if (activeBits == 0)
			return default;
		// We have EltBitwidth bits, the *minimal* chunk size is ActiveBits,
		// into how many chunks can we split our element width?
		EVT newScalarIntVT = default;
		EVT newIntVT = default;
		int? factor = null;
		// We can split the element into at least two chunks, but not into more
		// than |_ EltBitwidth / ActiveBits _| chunks. Find a largest split factor
		// for which the element width is a multiple of it,
		// and the resulting types/operations on that chunk width are legal.
		for (int scale = eltBitwidth / activeBits; scale >= 2; scale--)
		{
			if ((eltBitwidth % scale) != 0)
				continue;
			int chunkBitwidth = eltBitwidth / scale;
			newScalarIntVT = EVT.Integer(chunkBitwidth);
			newIntVT = EVT.Vector(newScalarIntVT, scale * n.NumOperands);
			if (!mTLI.IsTypeLegal(newScalarIntVT) || !mTLI.IsTypeLegal(newIntVT) || (mLegalOperations &&
				!(mTLI.IsOperationLegalOrCustom(ISD.TRUNCATE, newScalarIntVT) && mTLI.IsOperationLegalOrCustom(ISD.BUILD_VECTOR, newIntVT))))
				continue;
			factor = scale;
			break;
		}
		if (!factor.HasValue)
			return default;
		SDLoc loc = n;
		let zeroOp = mDAG.GetConstant(0, loc, newScalarIntVT);
		// Recreate the BUILD_VECTOR, with elements now being Factor times smaller.
		let newOps = scope List<SDValue>();
		newOps.Reserve(newIntVT.Count);
		for (int i < n.NumOperands)
		{
			var op = n[i];
			let srcOpIdx = i;
			if (knownZeroOps[srcOpIdx])
			{
				newOps.Resize(newOps.Count + factor.Value, zeroOp);
				continue;
			}
			op = mDAG.GetBitcast(opIntVT, op);
			op = mDAG.GetNode(ISD.TRUNCATE, loc, newScalarIntVT, op);
			newOps.Add(op);
			newOps.Resize(newOps.Count + factor.Value - 1, zeroOp);
		}
		var newBV = mDAG.GetBuildVector(newIntVT, loc, newOps);
		newBV = mDAG.GetBitcast(type, newBV);
		return newBV;
	}

	SDValue VisitBUILDVECTOR(SDNode n)
	{
		let type = n.GetType(0);
		// A vector built entirely of undefs is undef.
		if (SDPattern.AllOperandsUndef(n))
			return mDAG.GetUndef(type);
		// If this is a splat of a bitcast from another vector, change to a
		// concat_vector.
		// For example:
		//   (build_vector (i64 (bitcast (v2i32 X))), (i64 (bitcast (v2i32 X)))) ->
		//     (v2i64 (bitcast (concat_vectors (v2i32 X), (v2i32 X))))
		// If X is a build_vector itself, the concat can become a larger build_vector.
		// TODO: Maybe this is useful for non-splat too?
		if (!mLegalOperations)
		{
			var splat = ((BuildVectorSDNode)n).GetSplatValue();
			// Only change build_vector to a concat_vector if the splat value type is
			// same as the vector element type.
			if (splat.IsValid && (splat.Type == type.Scalar))
			{
				splat = SDPattern.PeekThroughBitcasts(splat);
				let srcVT = splat.Type;
				if (srcVT.IsVector)
				{
					int numElts = n.NumOperands * srcVT.Count;
					let newVT = EVT.Vector(srcVT.Scalar, numElts, srcVT.IsScalableVector);
					if (!mLegalTypes || mTLI.IsTypeLegal(newVT))
					{
						let ops = scope List<SDValue>()..Resize(n.NumOperands, splat);
						let concat = mDAG.GetNode(ISD.CONCAT_VECTORS, n, newVT, ops);
						return mDAG.GetBitcast(type, concat);
					}
				}
			}
		}
		// Check if we can express BUILD VECTOR via subvector extract.
		if (!mLegalTypes && (n.NumOperands > 1))
		{
			let op0 = n[0];
			uint64 CheckElem(SDValue op)
			{
				// Upstream reads an operand of op0 even if it has none.
				if ((op.Opcode == ISD.EXTRACT_VECTOR_ELT) && (op0.Opcode == ISD.EXTRACT_VECTOR_ELT) && (op0[0] == op[0]))
				{
					if (let cNode = op[1].mNode as ConstantSDNode)
						return cNode.ZExtValue;
				}
				return (uint64)-1;
			}
			int offset = (int)CheckElem(op0);
			for (int i = 0; i < n.NumOperands; i++)
			{
				if ((uint64)(offset + i) != CheckElem(n[i]))
				{
					offset = -1;
					break;
				}
			}
			if ((offset == 0) && (op0[0].Type == n.GetType(0)))
				return op0[0];
			if ((offset != -1) && ((offset % n.GetType(0).Count) == 0))
				return mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, n, n.GetType(0), op0[0], op0[1]);
		}
		let v = ConvertBuildVecZextToZext(n);
		if (v.IsValid)
			return v;
		let v = ConvertBuildVecZextToBuildVecWithZeros(n);
		if (v.IsValid)
			return v;
		let v = ReduceBuildVecExtToExtBuildVec(n);
		if (v.IsValid)
			return v;
		let v = ReduceBuildVecTruncToBitCast(n);
		if (v.IsValid)
			return v;
		let v = ReduceBuildVecToShuffle(n);
		if (v.IsValid)
			return v;
		// A splat of a single element is a SPLAT_VECTOR if supported on the target.
		// Do this late as some of the above may replace the splat.
		if (mTLI.GetOperationAction(ISD.SPLAT_VECTOR, type) != .Expand)
		{
			let v = ((BuildVectorSDNode)n).GetSplatValue();
			if (v.IsValid)
				return mDAG.GetNode(ISD.SPLAT_VECTOR, n, type, v);
		}
		return default;
	}
}
