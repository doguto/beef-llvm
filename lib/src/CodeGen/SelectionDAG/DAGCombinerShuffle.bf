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
	/// Try to convert a wide shuffle of concatenated vectors into 2 narrow shuffles
	/// followed by concatenation. Narrow vector ops may have better performance
	/// than wide ops, and this can unlock further narrowing of other vector ops.
	/// Targets can invert this transform later if it is not profitable.
	SDValue FoldShuffleOfConcatUndefs(ShuffleVectorSDNode shuf, SelectionDAG dag)
	{
		let n0 = shuf[0];
		let n1 = shuf[1];
		if ((n0.Opcode != ISD.CONCAT_VECTORS) || (n0.NumOperands != 2) || (n1.Opcode != ISD.CONCAT_VECTORS) || (n1.NumOperands != 2) || !n0[1].IsUndef ||
			!n1[1].IsUndef)
			return default;
		// Split the wide shuffle mask into halves. Any mask element that is accessing
		// operand 1 is offset down to account for narrowing of the vectors.
		let mask = shuf.Mask;
		let type = shuf.GetType(0);
		let numElts = type.Count;
		int halfNumElts = numElts / 2;
		let mask0 = scope List<int32>()..Resize(halfNumElts, -1);
		let mask1 = scope List<int32>()..Resize(halfNumElts, -1);
		for (int i = 0; i != numElts; i++)
		{
			if (mask[i] == -1)
				continue;
			// If we reference the upper (undef) subvector then the element is undef.
			if ((mask[i] % numElts) >= halfNumElts)
				continue;
			int m = (mask[i] < numElts) ? mask[i] : (mask[i] - halfNumElts);
			if (i < halfNumElts)
				mask0[i] = (int32)m;
			else
				mask1[i - halfNumElts] = (int32)m;
		}
		// Ask the target if this is a valid transform.
		let tli = dag.mTLI;
		let halfVT = EVT.Vector(type.Scalar, halfNumElts, type.IsScalableVector);
		if (!tli.IsShuffleMaskLegal(mask0, halfVT) || !tli.IsShuffleMaskLegal(mask1, halfVT))
			return default;
		// shuffle (concat X, undef), (concat Y, undef), Mask -->
		// concat (shuffle X, Y, Mask0), (shuffle X, Y, Mask1)
		let x = n0[0];
		let y = n1[0];
		SDLoc loc = shuf;
		let shuf0 = dag.GetVectorShuffle(halfVT, loc, x, y, mask0);
		let shuf1 = dag.GetVectorShuffle(halfVT, loc, x, y, mask1);
		return dag.GetNode(ISD.CONCAT_VECTORS, loc, type, shuf0, shuf1);
	}

	/// Tries to turn a shuffle of two CONCAT_VECTORS into a single concat,
	/// or turn a shuffle of a single concat into simpler shuffle then concat.
	SDValue PartitionShuffleOfConcats(SDNode n, SelectionDAG dag)
	{
		let type = n.GetType(0);
		let numElts = type.Count;
		var n0 = n[0];
		var n1 = n[1];
		let svn = (ShuffleVectorSDNode)n;
		let mask = svn.Mask;
		let ops = scope List<SDValue>();
		let concatVT = n0[0].Type;
		let numElemsPerConcat = concatVT.Count;
		int numConcats = numElts / numElemsPerConcat;
		// Special case: shuffle(concat(A,B)) can be more efficiently represented
		// as concat(shuffle(A,B),UNDEF) if the shuffle doesn't set any of the high
		// half vector elements.
		if (((numElemsPerConcat * 2) == numElts) && n1.IsUndef && Algorithms.AllOf(mask.Slice(numElemsPerConcat, numElemsPerConcat), scope (i) => i == -1))
		{
			n0 = dag.GetVectorShuffle(concatVT, n, n0[0], n0[1], mask.Slice(0, numElemsPerConcat));
			n1 = dag.GetUndef(concatVT);
			return dag.GetNode(ISD.CONCAT_VECTORS, n, type, n0, n1);
		}
		// Look at every vector that's inserted. We're looking for exact
		// subvector-sized copies from a concatenated vector
		for (int i = 0; i != numConcats; i++)
		{
			int begin = i * numElemsPerConcat;
			var subMask = mask.Slice(begin, numElemsPerConcat);
			// Make sure we're dealing with a copy.
			if (Algorithms.AllOf(subMask, scope (i) => i == -1))
			{
				ops.Add(dag.GetUndef(concatVT));
				continue;
			}
			int opIdx = -1;
			for (int i = 0; i != numElemsPerConcat; i++)
			{
				if (subMask[i] == -1)
					continue;
				if ((subMask[i] % numElemsPerConcat) != i)
					return default;
				int eltOpIdx = subMask[i] / numElemsPerConcat;
				if ((0 <= opIdx) && (eltOpIdx != opIdx))
					return default;
				opIdx = eltOpIdx;
			}
			if (opIdx < n0.NumOperands)
				ops.Add(n0[opIdx]);
			else
				ops.Add(n1[opIdx - n0.NumOperands]);
		}
		return dag.GetNode(ISD.CONCAT_VECTORS, n, type, ops);
	}

	/// Attempt to combine a shuffle of 2 inputs of 'scalar sources' -
	/// BUILD_VECTOR or SCALAR_TO_VECTOR into a single BUILD_VECTOR.
	/// SHUFFLE(BUILD_VECTOR(), BUILD_VECTOR()) -> BUILD_VECTOR() is always
	/// a simplification in some sense, but it isn't appropriate in general: some
	/// BUILD_VECTORs are substantially cheaper than others. The general case
	/// of a BUILD_VECTOR requires inserting each element individually (or
	/// performing the equivalent in a temporary stack variable). A BUILD_VECTOR of
	/// all constants is a single constant pool load.  A BUILD_VECTOR where each
	/// element is identical is a splat.  A BUILD_VECTOR where most of the operands
	/// are undef lowers to a small number of element insertions.
	/// To deal with this, we currently use a bunch of mostly arbitrary heuristics.
	/// We don't fold shuffles where one side is a non-zero constant, and we don't
	/// fold shuffles if the resulting (non-splat) BUILD_VECTOR would have duplicate
	/// non-constant operands. This seems to work out reasonably well in practice.
	SDValue CombineShuffleOfScalars(ShuffleVectorSDNode svn, SelectionDAG dag, TargetLowering tli)
	{
		let type = svn.GetType(0);
		let numElts = type.Count;
		var n0 = svn[0];
		var n1 = svn[1];
		if (!n0.mNode.HasOneUse)
			return default;
		// If only one of N1,N2 is constant, bail out if it is not ALL_ZEROS as
		// discussed above.
		if (!n1.IsUndef)
		{
			if (!n1.mNode.HasOneUse)
				return default;
			let n0AnyConst = IsAnyConstantBuildVector(n0);
			let n1AnyConst = IsAnyConstantBuildVector(n1);
			if (n0AnyConst && !n1AnyConst && !SDPattern.IsBuildVectorAllZeros(n0.mNode))
				return default;
			if (!n0AnyConst && n1AnyConst && !SDPattern.IsBuildVectorAllZeros(n1.mNode))
				return default;
		}
		// If both inputs are splats of the same value then we can safely merge this
		// to a single BUILD_VECTOR with undef elements based on the shuffle mask.
		var isSplat = false;
		let bv0 = n0.mNode as BuildVectorSDNode;
		let bv1 = n1.mNode as BuildVectorSDNode;
		if ((bv0 != null) && (bv1 != null))
		{
			let splat0 = bv0.GetSplatValue();
			if (splat0.IsValid)
				isSplat = splat0 == bv1.GetSplatValue();
		}
		let ops = scope List<SDValue>();
		let duplicateOps = scope HashSet<SDValue>();
		for (let m in svn.Mask)
		{
			var op = dag.GetUndef(type.Scalar);
			if (m >= 0)
			{
				int idx = (m < numElts) ? m : (m - numElts);
				let s = (m < numElts) ? n0 : n1;
				if (s.Opcode == ISD.BUILD_VECTOR)
					op = s[idx];
				else if (s.Opcode == ISD.SCALAR_TO_VECTOR)
				{
					let op0 = s[0];
					op = (idx == 0) ? op0 : dag.GetUndef(op0.Type);
				}
				else
				{
					// Operand can't be combined - bail out.
					return default;
				}
			}
			// Don't duplicate a non-constant BUILD_VECTOR operand unless we're
			// generating a splat; semantically, this is fine, but it's likely to
			// generate low-quality code if the target can't reconstruct an appropriate
			// shuffle.
			if (!op.IsUndef && !SDPattern.IsIntOrFPConstant(op))
			{
				if (!isSplat && !duplicateOps.Add(op))
					return default;
			}
			ops.Add(op);
		}
		// BUILD_VECTOR requires all inputs to be of the same type, find the
		// maximum type and extend them all.
		var svt = type.Scalar;
		if (svt.IsInteger)
		{
			for (let op in ops)
				svt = svt.BitsLT(op.Type) ? op.Type : svt;
		}
		if (svt != type.Scalar)
		{
			for (var op in ref ops)
				op = op.IsUndef ? dag.GetUndef(svt) : (tli.IsZExtFree(op.Type, svt) ? dag.GetZExtOrTrunc(op, svn, svt) : dag.GetSExtOrTrunc(op, svn, svt));
		}
		return dag.GetBuildVector(type, svn, ops);
	}

	/// Match shuffles that can be converted to *_vector_extend_in_reg.
	/// This is often generated during legalization.
	/// e.g. v4i32 <0,u,1,u> -> (v2i64 any_vector_extend_in_reg(v4i32 src)),
	/// and returns the EVT to which the extension should be performed.
	/// NOTE: this assumes that the src is the first operand of the shuffle.
	static EVT? CanCombineShuffleToExtendVectorInreg(int32 opcode, EVT type, delegate bool(int) match, SelectionDAG dag, TargetLowering tli, bool legalTypes,
		bool legalOperations)
	{
		let isBigEndian = dag.mDataLayout.mBigEndian;
		// TODO Add support for big-endian when we have a test case.
		if (!type.IsInteger || isBigEndian)
			return null;
		let numElts = type.Count;
		int eltSizeInBits = type.ScalarBits;
		// Attempt to match a '*_extend_vector_inreg' shuffle, we just search for
		// power-of-2 extensions as they are the most likely.
		// FIXME: should try Scale == NumElts case too,
		for (int scale = 2; scale < numElts; scale *= 2)
		{
			// The vector width must be a multiple of Scale.
			if ((numElts % scale) != 0)
				continue;
			let outSVT = EVT.Integer(eltSizeInBits * scale);
			let outVT = EVT.Vector(outSVT, numElts / scale, type.IsScalableVector);
			if ((legalTypes && !tli.IsTypeLegal(outVT)) || (legalOperations && !tli.IsOperationLegalOrCustom(opcode, outVT)))
				continue;
			if (match(scale))
				return outVT;
		}
		return null;
	}

	/// Match shuffles that can be converted to any_vector_extend_in_reg.
	/// This is often generated during legalization.
	/// e.g. v4i32 <0,u,1,u> -> (v2i64 any_vector_extend_in_reg(v4i32 src))
	SDValue CombineShuffleToAnyExtendVectorInreg(ShuffleVectorSDNode svn, SelectionDAG dag, TargetLowering tli, bool legalOperations)
	{
		let type = svn.GetType(0);
		let isBigEndian = dag.mDataLayout.mBigEndian;
		// TODO Add support for big-endian when we have a test case.
		if (!type.IsInteger || isBigEndian)
			return default;
		let numElts = type.Count;
		let mask = svn.Mask;
		// shuffle<0,-1,1,-1> == (v2i64 anyextend_vector_inreg(v4i32))
		bool IsAnyExtend(int scale)
		{
			for (int i = 0; i != numElts; i++)
			{
				if (mask[i] < 0)
					continue;
				if (((i % scale) == 0) && (mask[i] == (i / scale)))
					continue;
				return false;
			}
			return true;
		}
		int32 opcode = ISD.ANY_EXTEND_VECTOR_INREG;
		let n0 = svn[0];
		// Never create an illegal type. Only create unsupported operations if we
		// are pre-legalization.
		let outVT = CanCombineShuffleToExtendVectorInreg(opcode, type, scope => IsAnyExtend, dag, tli, true, legalOperations);
		if (!outVT.HasValue)
			return default;
		return dag.GetBitcast(type, dag.GetNode(opcode, svn, outVT.Value, n0));
	}

	/// Match shuffles that can be converted to zero_extend_vector_inreg.
	/// This is often generated during legalization.
	/// e.g. v4i32 <0,z,1,u> -> (v2i64 zero_extend_vector_inreg(v4i32 src))
	SDValue CombineShuffleToZeroExtendVectorInReg(ShuffleVectorSDNode svn, SelectionDAG dag, TargetLowering tli, bool legalOperations)
	{
		let legalTypes = true;
		let type = svn.GetType(0);
		var numElts = type.Count;
		int eltSizeInBits = type.ScalarBits;
		// TODO: add support for big-endian when we have a test case.
		let isBigEndian = dag.mDataLayout.mBigEndian;
		if (!type.IsInteger || isBigEndian)
			return default;
		let mask = scope List<int32>(svn.Mask);
		// Which elements of which operand does this shuffle demand?
		APInt[2] opsDemandedElts = .(APInt(numElts, 0), APInt(numElts, 0));
		for (let indice in mask)
		{
			if (indice >= 0)
				opsDemandedElts[indice / numElts].SetBit(indice % numElts);
		}
		// Element-wise(!), which of these demanded elements are know to be zero?
		APInt[2] opsKnownZeroElts = ?;
		for (let i < 2)
			opsKnownZeroElts[i] = dag.ComputeVectorKnownZeroElements(svn[i], opsDemandedElts[i]);
		// Manifest zeroable element knowledge in the shuffle mask.
		// NOTE: we don't have 'zeroable' sentinel value in generic DAG,
		//       this is a local invention, but it won't leak into DAG.
		var hadZeroableElts = false;
		for (var indice in ref mask)
		{
			if ((indice >= 0) && opsKnownZeroElts[indice / numElts][indice % numElts])
			{
				indice = -2;
				// Zeroable element.
				hadZeroableElts = true;
			}
		}
		// Don't proceed unless we've refined at least one zeroable mask indice.
		// If we didn't, then we are still trying to match the same shuffle mask
		// we previously tried to match as ISD::ANY_EXTEND_VECTOR_INREG,
		// and evidently failed. Proceeding will lead to endless combine loops.
		if (!hadZeroableElts)
			return default;
		// The shuffle may be more fine-grained than we want. Widen elements first.
		// FIXME: should we do this before manifesting zeroable shuffle mask indices?
		let scaledMask = scope List<int32>();
		VectorUtils.GetShuffleMaskWithWidestElts(mask, scaledMask);
		int prescale = mask.Count / scaledMask.Count;
		numElts = scaledMask.Count;
		eltSizeInBits *= prescale;
		let prescaledVT = EVT.Vector(EVT.Integer(eltSizeInBits), numElts, type.IsScalableVector);
		if (legalTypes && !tli.IsTypeLegal(prescaledVT) && tli.IsTypeLegal(type))
			return default;
		// For example,
		// shuffle<0,z,1,-1> == (v2i64 zero_extend_vector_inreg(v4i32))
		// But not shuffle<z,z,1,-1> and not shuffle<0,z,z,-1> ! (for same types)
		bool IsZeroExtend(int scale)
		{
			var mask = (Span<int32>)scaledMask;
			int numSrcElts = numElts / scale;
			for (int srcElt = 0; srcElt != numSrcElts; srcElt++)
			{
				// Analyze the shuffle mask in Scale-sized chunks.
				let maskChunk = mask.Slice(0, scale);
				mask = mask.Slice(maskChunk.Count);
				// The first indice in this chunk must be SrcElt, but not zero!
				// FIXME: undef should be fine, but that results in more-defined result.
				let firstIndice = maskChunk[0];
				if (firstIndice != srcElt)
					return false;
				// The rest of the indices in this chunk must be zeros.
				// FIXME: undef should be fine, but that results in more-defined result.
				if (!Algorithms.AllOf(maskChunk.Slice(1), scope (indice) => indice == -2))
					return false;
			}
			return true;
		}
		int32 opcode = ISD.ZERO_EXTEND_VECTOR_INREG;
		for (let commuted in bool[?](false, true))
		{
			let op = svn[!commuted ? 0 : 1];
			if (commuted)
				ShuffleVectorSDNode.CommuteMask(scaledMask);
			let outVT = CanCombineShuffleToExtendVectorInreg(opcode, prescaledVT, scope => IsZeroExtend, dag, tli, legalTypes, legalOperations);
			if (outVT.HasValue)
				return dag.GetBitcast(type, dag.GetNode(opcode, svn, outVT.Value, dag.GetBitcast(prescaledVT, op)));
		}
		return default;
	}

	/// Detect 'truncate_vector_inreg' style shuffles that pack the lower parts of
	/// each source element of a large type into the lowest elements of a smaller
	/// destination type. This is often generated during legalization.
	/// If the source node itself was a '*_extend_vector_inreg' node then we should
	/// then be able to remove it.
	SDValue CombineTruncationShuffle(ShuffleVectorSDNode svn, SelectionDAG dag)
	{
		let type = svn.GetType(0);
		let isBigEndian = dag.mDataLayout.mBigEndian;
		// TODO Add support for big-endian when we have a test case.
		if (!type.IsInteger || isBigEndian)
			return default;
		let n0 = SDPattern.PeekThroughBitcasts(svn[0]);
		int32 opcode = n0.Opcode;
		if (!SDPattern.IsExtVecInRegOpcode(opcode))
			return default;
		let n00 = n0[0];
		let mask = svn.Mask;
		let numElts = type.Count;
		int eltSizeInBits = type.ScalarBits;
		int extSrcSizeInBits = n00.ScalarBits;
		int extDstSizeInBits = n0.ScalarBits;
		if ((extDstSizeInBits % extSrcSizeInBits) != 0)
			return default;
		int extScale = extDstSizeInBits / extSrcSizeInBits;
		// (v4i32 truncate_vector_inreg(v2i64)) == shuffle<0,2-1,-1>
		// (v8i16 truncate_vector_inreg(v4i32)) == shuffle<0,2,4,6,-1,-1,-1,-1>
		// (v8i16 truncate_vector_inreg(v2i64)) == shuffle<0,4,-1,-1,-1,-1,-1,-1>
		bool IsTruncate(int scale)
		{
			for (int i = 0; i != numElts; i++)
			{
				if (mask[i] < 0)
					continue;
				if (((i * scale) < numElts) && (mask[i] == (i * scale)))
					continue;
				return false;
			}
			return true;
		}
		// At the moment we just handle the case where we've truncated back to the
		// same size as before the extension.
		// TODO: handle more extension/truncation cases as cases arise.
		if (eltSizeInBits != extSrcSizeInBits)
			return default;
		if (type.Bits != n00.Bits)
			return default;
		// We can remove *extend_vector_inreg only if the truncation happens at
		// the same scale as the extension.
		if (IsTruncate(extScale))
			return dag.GetBitcast(type, n00);
		return default;
	}

	/// Combine shuffles of splat-shuffles of the form:
	/// shuffle (shuffle V, undef, splat-mask), undef, M
	/// If splat-mask contains undef elements, we need to be careful about
	/// introducing undef's in the folded mask which are not the result of composing
	/// the masks of the shuffles.
	SDValue CombineShuffleOfSplatVal(ShuffleVectorSDNode shuf, SelectionDAG dag)
	{
		let type = shuf.GetType(0);
		let numElts = type.Count;
		if (!shuf[1].IsUndef)
			return default;
		// See if this unary non-splat shuffle actually *is* a splat shuffle,
		// in disguise, with all demanded elements being identical.
		// FIXME: this can be done per-operand.
		if (!shuf.IsSplat)
		{
			var demandedElts = APInt(numElts, 0);
			for (let idx in shuf.Mask)
			{
				if (idx < 0)
					continue;
				// Ignore sentinel indices.
				demandedElts.SetBit(idx);
			}
			APInt undefElts = default;
			if (dag.IsSplatValue(shuf[0], demandedElts, ref undefElts))
			{
				// Even if all demanded elements are splat, some of them could be undef.
				// Which lowest demanded element is *not* known-undef?
				int? minNonUndefIdx = null;
				for (let idx in shuf.Mask)
				{
					if ((idx < 0) || undefElts[idx])
						continue;
					// Ignore sentinel indices, and undef elements.
					minNonUndefIdx = minNonUndefIdx.HasValue ? Math.Min(idx, minNonUndefIdx.Value) : idx;
				}
				if (!minNonUndefIdx.HasValue)
					return dag.GetUndef(type);
				// All undef - result is undef.
				let splatMask = scope List<int32>(shuf.Mask);
				for (var idx in ref splatMask)
				{
					if (idx < 0)
						continue;
					// Passthrough sentinel indices.
					// Otherwise, just pick the lowest demanded non-undef element.
					// Or sentinel undef, if we know we'd pick a known-undef element.
					idx = undefElts[idx] ? -1 : (int32)minNonUndefIdx.Value;
				}
				return dag.GetVectorShuffle(type, shuf, shuf[0], shuf[1], splatMask);
			}
		}
		// If the inner operand is a known splat with no undefs, just return that directly.
		// TODO: Create DemandedElts mask from Shuf's mask.
		// TODO: Allow undef elements and merge with the shuffle code below.
		if (dag.IsSplatValue(shuf[0], false))
			return shuf[0];
		let splat = shuf[0].mNode as ShuffleVectorSDNode;
		if ((splat == null) || !splat.IsSplat)
			return default;
		let shufMask = shuf.Mask;
		let splatMask = splat.Mask;
		// Prefer simplifying to the splat-shuffle, if possible. This is legal if
		// every undef mask element in the splat-shuffle has a corresponding undef
		// element in the user-shuffle's mask or if the composition of mask elements
		// would result in undef.
		// Examples for (shuffle (shuffle v, undef, SplatMask), undef, UserMask):
		// * UserMask=[0,2,u,u], SplatMask=[2,u,2,u] -> [2,2,u,u]
		//   In this case it is not legal to simplify to the splat-shuffle because we
		//   may be exposing the users of the shuffle an undef element at index 1
		//   which was not there before the combine.
		// * UserMask=[0,u,2,u], SplatMask=[2,u,2,u] -> [2,u,2,u]
		//   In this case the composition of masks yields SplatMask, so it's ok to
		//   simplify to the splat-shuffle.
		// * UserMask=[3,u,2,u], SplatMask=[2,u,2,u] -> [u,u,2,u]
		//   In this case the composed mask includes all undef elements of SplatMask
		//   and in addition sets element zero to undef. It is safe to simplify to
		//   the splat-shuffle.
		bool CanSimplifyToExistingSplat(Span<int32> userMask, Span<int32> splatMask)
		{
			let e = userMask.Count;
			for (int i = 0; i != e; i++)
			{
				if ((userMask[i] != -1) && (splatMask[i] == -1) && (splatMask[userMask[i]] != -1))
					return false;
			}
			return true;
		}
		if (CanSimplifyToExistingSplat(shufMask, splatMask))
			return shuf[0];
		// Create a new shuffle with a mask that is composed of the two shuffles'
		// masks.
		let newMask = scope List<int32>();
		for (let idx in shufMask)
			newMask.Add((idx == -1) ? -1 : splatMask[idx]);
		return dag.GetVectorShuffle(splat.GetType(0), splat, splat[0], splat[1], newMask);
	}

	/// Combine shuffles of bitcasts into a shuffle of the bitcast type, providing
	/// the mask can be treated as a larger type.
	SDValue CombineShuffleOfBitcast(ShuffleVectorSDNode svn, SelectionDAG dag, TargetLowering tli, bool legalOperations)
	{
		var op0 = svn[0];
		var op1 = svn[1];
		let type = svn.GetType(0);
		if (op0.Opcode != ISD.BITCAST)
			return default;
		let inVT = op0[0].Type;
		if (!inVT.IsVector || (!op1.IsUndef && ((op1.Opcode != ISD.BITCAST) || (op1[0].Type != inVT))))
			return default;
		if (IsAnyConstantBuildVector(op0[0]) && (op1.IsUndef || IsAnyConstantBuildVector(op1[0])))
			return default;
		let vtLanes = type.Count;
		let inLanes = inVT.Count;
		if ((vtLanes <= inLanes) || ((vtLanes % inLanes) != 0) || (legalOperations && !tli.IsOperationLegalOrCustom(ISD.VECTOR_SHUFFLE, inVT)))
			return default;
		int factor = vtLanes / inLanes;
		// Check that each group of lanes in the mask are either undef or make a valid
		// mask for the wider lane type.
		let mask = svn.Mask;
		let newMask = scope List<int32>();
		if (!VectorUtils.WidenShuffleMaskElts(factor, mask, newMask))
			return default;
		if (!tli.IsShuffleMaskLegal(newMask, inVT))
			return default;
		// Create the new shuffle with the new mask and bitcast it back to the
		// original type.
		SDLoc loc = svn;
		op0 = op0[0];
		op1 = op1.IsUndef ? dag.GetUndef(inVT) : op1[0];
		let newShuf = dag.GetVectorShuffle(inVT, loc, op0, op1, newMask);
		return dag.GetBitcast(type, newShuf);
	}

	/// Combine shuffle of shuffle of the form:
	/// shuf (shuf X, undef, InnerMask), undef, OuterMask --> splat X
	SDValue FormSplatFromShuffles(ShuffleVectorSDNode outerShuf, SelectionDAG dag)
	{
		if (!outerShuf[1].IsUndef)
			return default;
		let innerShuf = outerShuf[0].mNode as ShuffleVectorSDNode;
		if ((innerShuf == null) || !innerShuf[1].IsUndef)
			return default;
		let outerMask = outerShuf.Mask;
		let innerMask = innerShuf.Mask;
		let numElts = outerMask.Count;
		let combinedMask = scope List<int32>()..Resize(numElts, -1);
		int splatIndex = -1;
		for (int i = 0; i != numElts; i++)
		{
			// Undef lanes remain undef.
			let outerMaskElt = outerMask[i];
			if (outerMaskElt == -1)
				continue;
			// Peek through the shuffle masks to get the underlying source element.
			let innerMaskElt = innerMask[outerMaskElt];
			if (innerMaskElt == -1)
				continue;
			// Initialize the splatted element.
			if (splatIndex == -1)
				splatIndex = innerMaskElt;
			// Non-matching index - this is not a splat.
			if (splatIndex != innerMaskElt)
				return default;
			combinedMask[i] = innerMaskElt;
		}
		// TODO: The transform may be a win even if the mask is not legal.
		let type = outerShuf.GetType(0);
		if (!dag.mTLI.IsShuffleMaskLegal(combinedMask, type))
			return default;
		return dag.GetVectorShuffle(type, outerShuf, innerShuf[0], innerShuf[1], combinedMask);
	}

	/// If the shuffle mask is taking exactly one element from the first vector
	/// operand and passing through all other elements from the second vector
	/// operand, return the index of the mask element that is choosing an element
	/// from the first operand. Otherwise, return -1.
	int GetShuffleMaskIndexOfOneElementFromOp0IntoOp1(Span<int32> mask)
	{
		let maskSize = mask.Count;
		int eltFromOp0 = -1;
		// TODO: This does not match if there are undef elements in the shuffle mask.
		// Should we ignore undefs in the shuffle mask instead? The trade-off is
		// removing an instruction (a shuffle), but losing the knowledge that some
		// vector lanes are not needed.
		for (int i = 0; i != maskSize; i++)
		{
			if ((mask[i] >= 0) && (mask[i] < maskSize))
			{
				// We're looking for a shuffle of exactly one element from operand 0.
				if (eltFromOp0 != -1)
					return -1;
				eltFromOp0 = i;
			}
			else if (mask[i] != (i + maskSize))
			{
				// Nothing from operand 1 can change lanes.
				return -1;
			}
		}
		return eltFromOp0;
	}

	/// If a shuffle inserts exactly one element from a source vector operand into
	/// another vector operand and we can access the specified element as a scalar,
	/// then we can eliminate the shuffle.
	SDValue ReplaceShuffleOfInsert(ShuffleVectorSDNode shuf)
	{
		// First, check if we are taking one element of a vector and shuffling that
		// element into another vector.
		var mask = shuf.Mask;
		let commutedMask = scope List<int32>(mask);
		var op0 = shuf[0];
		var op1 = shuf[1];
		var shufOp0Index = GetShuffleMaskIndexOfOneElementFromOp0IntoOp1(mask);
		if (shufOp0Index == -1)
		{
			// Commute mask and check again.
			ShuffleVectorSDNode.CommuteMask(commutedMask);
			shufOp0Index = GetShuffleMaskIndexOfOneElementFromOp0IntoOp1(commutedMask);
			if (shufOp0Index == -1)
				return default;
			// Commute operands to match the commuted shuffle mask.
			Swap!(op0, op1);
			mask = commutedMask;
		}
		// The shuffle inserts exactly one element from operand 0 into operand 1.
		// Now see if we can access that element as a scalar via a real insert element
		// instruction.
		// TODO: We can try harder to locate the element as a scalar. Examples: it
		// could be an operand of BUILD_VECTOR, or a constant.
		SDValue elt = default;
		if (SDMatch(op0, m_InsertElt(m_Value(), m_Value(ref elt), m_SpecificInt((uint64)mask[shufOp0Index]))))
		{
			// There's an existing insertelement with constant insertion index, so we
			// don't need to check the legality/profitability of a replacement operation
			// that differs at most in the constant value. The target should be able to
			// lower any of those in a similar way. If not, legalization will expand
			// this to a scalar-to-vector plus shuffle.
			// Note that the shuffle may move the scalar from the position that the
			// insert element used. Therefore, our new insert element occurs at the
			// shuffle's mask index value, not the insert's index value.
			// shuffle (insertelt v1, x, C), v2, mask --> insertelt v2, x, C'
			let newInsIndex = mDAG.GetVectorIdxConstant((uint64)shufOp0Index, shuf);
			return mDAG.GetNode(ISD.INSERT_VECTOR_ELT, shuf, op0.Type, op1, elt, newInsIndex);
		}
		if (!HasOperation(ISD.INSERT_VECTOR_ELT, op0.Type))
			return default;
		if (SDMatch(op0, m_UnaryOp(ISD.SCALAR_TO_VECTOR, m_Value(ref elt))) && (mask[shufOp0Index] == 0))
		{
			let newInsIndex = mDAG.GetVectorIdxConstant((uint64)shufOp0Index, shuf);
			return mDAG.GetNode(ISD.INSERT_VECTOR_ELT, shuf, op0.Type, op1, elt, newInsIndex);
		}
		return default;
	}

	/// If we have a unary shuffle of a shuffle, see if it can be folded away
	/// completely. This has the potential to lose undef knowledge because the first
	/// shuffle may not have an undef mask element where the second one does. So
	/// only call this after doing simplifications based on demanded elements.
	SDValue SimplifyShuffleOfShuffle(ShuffleVectorSDNode shuf)
	{
		// shuf (shuf0 X, Y, Mask0), undef, Mask
		let shuf0 = shuf[0].mNode as ShuffleVectorSDNode;
		if ((shuf0 == null) || !shuf[1].IsUndef)
			return default;
		let mask = shuf.Mask;
		let mask0 = shuf0.Mask;
		let e = mask.Count;
		for (int i = 0; i != e; i++)
		{
			// Ignore undef elements.
			if (mask[i] == -1)
				continue;
			// Is the element of the shuffle operand chosen by this shuffle the same as
			// the element chosen by the shuffle operand itself?
			if (mask0[mask[i]] != mask0[i])
				return default;
		}
		// Every element of this shuffle is identical to the result of the previous
		// shuffle, so we can replace this value.
		return shuf[0];
	}

	SDValue VisitVECTORSHUFFLE(SDNode n)
	{
		let type = n.GetType(0);
		let numElts = type.Count;
		var n0 = n[0];
		var n1 = n[1];
		// Canonicalize shuffle undef, undef -> undef
		if (n0.IsUndef && n1.IsUndef)
			return mDAG.GetUndef(type);
		let svn = (ShuffleVectorSDNode)n;
		// Canonicalize shuffle v, v -> v, undef
		if (n0 == n1)
		{
			let unaryMask = scope List<int32>(svn.Mask);
			for (var index in ref unaryMask)
			{
				if (index >= numElts)
					index -= (int32)numElts;
			}
			return mDAG.GetVectorShuffle(type, n, n0, mDAG.GetUndef(type), unaryMask);
		}
		// Canonicalize shuffle undef, v -> v, undef.  Commute the shuffle mask.
		if (n0.IsUndef)
			return mDAG.GetCommutedVectorShuffle(svn);
		// Remove references to rhs if it is undef
		if (n1.IsUndef)
		{
			var changed = false;
			let newMask = scope List<int32>();
			for (int i = 0; i != numElts; i++)
			{
				var idx = svn.Mask[i];
				if (idx >= numElts)
				{
					idx = -1;
					changed = true;
				}
				newMask.Add(idx);
			}
			if (changed)
				return mDAG.GetVectorShuffle(type, n, n0, n1, newMask);
		}
		let insElt = ReplaceShuffleOfInsert(svn);
		if (insElt.IsValid)
			return insElt;
		// A shuffle of a single vector that is a splatted value can always be folded.
		let v = CombineShuffleOfSplatVal(svn, mDAG);
		if (v.IsValid)
			return v;
		let v = FormSplatFromShuffles(svn, mDAG);
		if (v.IsValid)
			return v;
		// If it is a splat, check if the argument vector is another splat or a
		// build_vector.
		if (svn.IsSplat && (svn.SplatIndex < numElts))
		{
			let splatIndex = svn.SplatIndex;
			if (n0.HasOneUse && mTLI.IsExtractVecEltCheap(type, splatIndex) && mTLI.IsBinOp(n0.Opcode) && (n0.mNode.NumValues == 1))
			{
				// splat (vector_bo L, R), Index -->
				// splat (scalar_bo (extelt L, Index), (extelt R, Index))
				let l = n0[0];
				let r = n0[1];
				SDLoc loc = n;
				let eltVT = type.Scalar;
				let index = mDAG.GetVectorIdxConstant((uint64)splatIndex, loc);
				let extL = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, eltVT, l, index);
				let extR = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, eltVT, r, index);
				let newBO = mDAG.GetNode(n0.Opcode, loc, eltVT, extL, extR, n0.mNode.mFlags);
				let insert = mDAG.GetNode(ISD.SCALAR_TO_VECTOR, loc, type, newBO);
				let zeroMask = scope List<int32>()..Resize(type.Count, 0);
				return mDAG.GetVectorShuffle(type, loc, insert, mDAG.GetUndef(type), zeroMask);
			}
			// splat(scalar_to_vector(x), 0) -> build_vector(x,...,x)
			// splat(insert_vector_elt(v, x, c), c) -> build_vector(x,...,x)
			if ((!mLegalOperations || mTLI.IsOperationLegal(ISD.BUILD_VECTOR, type)) && n0.HasOneUse)
			{
				if ((n0.Opcode == ISD.SCALAR_TO_VECTOR) && (splatIndex == 0))
					return mDAG.GetSplatBuildVector(type, n, n0[0]);
				if (n0.Opcode == ISD.INSERT_VECTOR_ELT)
				{
					if (let idx = n0[2].mNode as ConstantSDNode)
					{
						if (idx.APIntValue == ((uint64)splatIndex))
							return mDAG.GetSplatBuildVector(type, n, n0[1]);
					}
				}
				// Look through a bitcast if LE and splatting lane 0, through to a
				// scalar_to_vector or a build_vector.
				if ((n0.Opcode == ISD.BITCAST) && n0[0].HasOneUse && (splatIndex == 0) && !mDAG.mDataLayout.mBigEndian &&
					((n0[0].Opcode == ISD.SCALAR_TO_VECTOR) || (n0[0].Opcode == ISD.BUILD_VECTOR)))
				{
					let n00vt = n0[0].Type;
					if ((type.ScalarBits <= n00vt.ScalarBits) && type.IsInteger && n00vt.IsInteger)
					{
						let inVT = mTLI.GetTypeToTransformTo(type.Scalar);
						let op = mDAG.GetZExtOrTrunc(n0[0][0], n, inVT);
						return mDAG.GetSplatBuildVector(type, n, op);
					}
				}
			}
			// If this is a bit convert that changes the element type of the vector but
			// not the number of vector elements, look through it.  Be careful not to
			// look though conversions that change things like v4f32 to v2f64.
			var v = n0.mNode;
			if (v.mOpcode == ISD.BITCAST)
			{
				let convInput = v[0];
				if (convInput.Type.IsVector && (convInput.Type.Count == numElts))
					v = convInput.mNode;
			}
			if (v.mOpcode == ISD.BUILD_VECTOR)
			{
				SDValue baseValue = default;
				var allSame = true;
				for (int i = 0; i != numElts; i++)
				{
					if (!v[i].IsUndef)
					{
						baseValue = v[i];
						break;
					}
				}
				// Splat of <u, u, u, u>, return <u, u, u, u>
				if (baseValue.mNode == null)
					return n0;
				for (int i = 0; i != numElts; i++)
				{
					if (v[i] != baseValue)
					{
						allSame = false;
						break;
					}
				}
				// Splat of <x, x, x, x>, return <x, x, x, x>
				if (allSame)
					return n0;
				// Canonicalize any other splat as a build_vector, but avoid defining any
				// undefined elements in the mask.
				let splatted = v[splatIndex];
				let ops = scope List<SDValue>()..Resize(numElts, splatted);
				let eltVT = splatted.Type;
				for (int i = 0; i != numElts; i++)
				{
					if (svn.Mask[i] < 0)
						ops[i] = mDAG.GetUndef(eltVT);
				}
				var newBV = mDAG.GetBuildVector(v.GetType(0), n, ops);
				// We may have jumped through bitcasts, so the type of the
				// BUILD_VECTOR may not match the type of the shuffle.
				if (v.GetType(0) != type)
					newBV = mDAG.GetBitcast(type, newBV);
				return newBV;
			}
		}
		// Simplify source operands based on shuffle mask.
		if (SimplifyDemandedVectorElts(SDValue(n, 0)))
			return SDValue(n, 0);
		// This is intentionally placed after demanded elements simplification because
		// it could eliminate knowledge of undef elements created by this shuffle.
		let shufOp = SimplifyShuffleOfShuffle(svn);
		if (shufOp.IsValid)
			return shufOp;
		// Match shuffles that can be converted to any_vector_extend_in_reg.
		let v = CombineShuffleToAnyExtendVectorInreg(svn, mDAG, mTLI, mLegalOperations);
		if (v.IsValid)
			return v;
		// Combine "truncate_vector_in_reg" style shuffles.
		let v = CombineTruncationShuffle(svn, mDAG);
		if (v.IsValid)
			return v;
		if ((n0.Opcode == ISD.CONCAT_VECTORS) && (mLevel < CombineLevel.AfterLegalizeVectorOps) && (n1.IsUndef || ((n1.Opcode == ISD.CONCAT_VECTORS) &&
			(n0[0].Type == n1[0].Type))))
		{
			let v = PartitionShuffleOfConcats(n, mDAG);
			if (v.IsValid)
				return v;
		}
		// A shuffle of a concat of the same narrow vector can be reduced to use
		// only low-half elements of a concat with undef:
		// shuf (concat X, X), undef, Mask --> shuf (concat X, undef), undef, Mask'
		if ((n0.Opcode == ISD.CONCAT_VECTORS) && n1.IsUndef && (n0.NumOperands == 2) && (n0[0] == n0[1]))
		{
			int halfNumElts = numElts / 2;
			let newMask = scope List<int32>();
			for (int i = 0; i != numElts; i++)
			{
				var idx = svn.Mask[i];
				if (idx >= halfNumElts)
					idx -= (int32)halfNumElts;
				newMask.Add(idx);
			}
			if (mTLI.IsShuffleMaskLegal(newMask, type))
			{
				let undefVec = mDAG.GetUndef(n0[0].Type);
				let newCat = mDAG.GetNode(ISD.CONCAT_VECTORS, n, type, n0[0], undefVec);
				return mDAG.GetVectorShuffle(type, n, newCat, n1, newMask);
			}
		}
		// See if we can replace a shuffle with an insert_subvector.
		// e.g. v2i32 into v8i32:
		// shuffle(lhs,concat(rhs0,rhs1,rhs2,rhs3),0,1,2,3,10,11,6,7).
		// --> insert_subvector(lhs,rhs1,4).
		if ((mLevel < CombineLevel.AfterLegalizeVectorOps) && mTLI.IsTypeLegal(type) && mTLI.IsOperationLegalOrCustom(ISD.INSERT_SUBVECTOR, type))
		{
			SDValue ShuffleToInsert(SDValue lhs, SDValue rhs, Span<int32> mask)
			{
				var mask;
				// Ensure RHS subvectors are legal.
				let subVT = rhs[0].Type;
				let numSubVecs = rhs.NumOperands;
				let numSubElts = subVT.Count;
				if (!mTLI.IsTypeLegal(subVT))
					return default;
				// Don't bother if we have an unary shuffle (matches undef + LHS elts).
				if (Algorithms.AllOf(mask, scope (m) => m < numElts))
					return default;
				// Search [NumSubElts] spans for RHS sequence.
				// TODO: Can we avoid nested loops to increase performance?
				let insertionMask = scope List<int32>()..Resize(numElts);
				for (int subVec = 0; subVec != numSubVecs; subVec++)
				{
					for (int subIdx = 0; subIdx != numElts; subIdx += numSubElts)
					{
						// Reset mask to identity.
						for (let i < insertionMask.Count)
							insertionMask[i] = (int32)i;
						// Add subvector insertion.
						for (let i < numSubElts)
							insertionMask[subIdx + i] = (int32)(numElts + (subVec * numSubElts) + i);
						// See if the shuffle mask matches the reference insertion mask.
						var matchingShuffle = true;
						for (int i = 0; i != numElts; i++)
						{
							let expectIdx = insertionMask[i];
							let actualIdx = mask[i];
							if ((0 <= actualIdx) && (expectIdx != actualIdx))
							{
								matchingShuffle = false;
								break;
							}
						}
						if (matchingShuffle)
							return mDAG.GetInsertSubvector(n, lhs, rhs[subVec], subIdx);
					}
				}
				return default;
			}
			let mask = svn.Mask;
			if (n1.Opcode == ISD.CONCAT_VECTORS)
			{
				let insertN1 = ShuffleToInsert(n0, n1, mask);
				if (insertN1.IsValid)
					return insertN1;
			}
			if (n0.Opcode == ISD.CONCAT_VECTORS)
			{
				let commuteMask = scope List<int32>(mask);
				ShuffleVectorSDNode.CommuteMask(commuteMask);
				let insertN0 = ShuffleToInsert(n1, n0, commuteMask);
				if (insertN0.IsValid)
					return insertN0;
			}
		}
		// If we're not performing a select/blend shuffle, see if we can convert the
		// shuffle into a AND node, with all the out-of-lane elements are known zero.
		if ((mLevel < CombineLevel.AfterLegalizeDAG) && mTLI.IsTypeLegal(type))
		{
			var isInLaneMask = true;
			let mask = svn.Mask;
			let clearMask = scope List<int32>()..Resize(numElts, -1);
			var demandedLHS = APInt.Zero(numElts);
			var demandedRHS = APInt.Zero(numElts);
			for (int i = 0; i != numElts; i++)
			{
				let m = mask[i];
				if (m < 0)
					continue;
				clearMask[i] = (int32)((m == i) ? i : (i + numElts));
				isInLaneMask &= (m == i) || (m == (i + numElts));
				if (m != i)
				{
					if (m < numElts)
						demandedLHS.SetBit(m);
					else
						demandedRHS.SetBit(m % numElts);
				}
			}
			// TODO: Should we try to mask with N1 as well?
			if (!isInLaneMask && (!demandedLHS.IsZero || !demandedRHS.IsZero) && (demandedLHS.IsZero || mDAG.MaskedVectorIsZero(n0, demandedLHS)) &&
				(demandedRHS.IsZero || mDAG.MaskedVectorIsZero(n1, demandedRHS)))
			{
				SDLoc loc = n;
				let intVT = type.ChangeVectorElementTypeToInteger();
				var intSVT = type.Scalar.ChangeTypeToInteger();
				// Transform the type to a legal type so that the buildvector constant
				// elements are not illegal. Make sure that the result is larger than the
				// original type, incase the value is split into two (eg i64->i32).
				if (!mTLI.IsTypeLegal(intSVT) && mLegalTypes)
					intSVT = mTLI.GetTypeToTransformTo(intSVT);
				if (intSVT.Bits >= intVT.ScalarBits)
				{
					let zeroElt = mDAG.GetConstant(0, loc, intSVT);
					let allOnesElt = mDAG.GetAllOnesConstant(loc, intSVT);
					let andMask = scope List<SDValue>()..Resize(numElts, mDAG.GetUndef(intSVT));
					for (int i = 0; i != numElts; i++)
					{
						if (0 <= mask[i])
							andMask[i] = (mask[i] == i) ? allOnesElt : zeroElt;
					}
					// See if a clear mask is legal instead of going via
					// XformToShuffleWithZero which loses UNDEF mask elements.
					if (mTLI.IsVectorClearMaskLegal(clearMask, intVT))
						return mDAG.GetBitcast(type, mDAG.GetVectorShuffle(intVT, loc, mDAG.GetBitcast(intVT, n0), mDAG.GetConstant(0, loc, intVT), clearMask));
					if (mTLI.IsOperationLegalOrCustom(ISD.AND, intVT))
						return mDAG.GetBitcast(type, mDAG.GetNode(ISD.AND, loc, intVT, mDAG.GetBitcast(intVT, n0), mDAG.GetBuildVector(intVT, loc, andMask)));
				}
			}
		}
		// Attempt to combine a shuffle of 2 inputs of 'scalar sources' -
		// BUILD_VECTOR or SCALAR_TO_VECTOR into a single BUILD_VECTOR.
		if ((mLevel < CombineLevel.AfterLegalizeDAG) && mTLI.IsTypeLegal(type))
		{
			let res = CombineShuffleOfScalars(svn, mDAG, mTLI);
			if (res.IsValid)
				return res;
		}
		// If this shuffle only has a single input that is a bitcasted shuffle,
		// attempt to merge the 2 shuffles and suitably bitcast the inputs/output
		// back to their original types.
		if ((n0.Opcode == ISD.BITCAST) && n0.HasOneUse && n1.IsUndef && (mLevel < CombineLevel.AfterLegalizeVectorOps) && mTLI.IsTypeLegal(type))
		{
			var bc0 = SDPattern.PeekThroughOneUseBitcasts(n0);
			if ((bc0.Opcode == ISD.VECTOR_SHUFFLE) && bc0.HasOneUse)
			{
				let svt = type.Scalar;
				let innerVT = bc0.mNode.GetType(0);
				let innerSVT = innerVT.Scalar;
				// Determine which shuffle works with the smaller scalar type.
				let scaleVT = svt.BitsLT(innerSVT) ? type : innerVT;
				let scaleSVT = scaleVT.Scalar;
				if (mTLI.IsTypeLegal(scaleVT) && (0 == (innerSVT.Bits % scaleSVT.Bits)) && (0 == (svt.Bits % scaleSVT.Bits)))
				{
					int innerScale = innerSVT.Bits / scaleSVT.Bits;
					int outerScale = svt.Bits / scaleSVT.Bits;
					// Scale the shuffle masks to the smaller scalar type.
					let innerSVN = (ShuffleVectorSDNode)bc0.mNode;
					let innerMask = scope List<int32>();
					let outerMask = scope List<int32>();
					VectorUtils.NarrowShuffleMaskElts(innerScale, innerSVN.Mask, innerMask);
					VectorUtils.NarrowShuffleMaskElts(outerScale, svn.Mask, outerMask);
					// Merge the shuffle masks.
					let newMask = scope List<int32>();
					for (let m in outerMask)
						newMask.Add((m < 0) ? -1 : innerMask[m]);
					// Test for shuffle mask legality over both commutations.
					var sv0 = bc0.mNode[0];
					var sv1 = bc0.mNode[1];
					var legalMask = mTLI.IsShuffleMaskLegal(newMask, scaleVT);
					if (!legalMask)
					{
						Swap!(sv0, sv1);
						ShuffleVectorSDNode.CommuteMask(newMask);
						legalMask = mTLI.IsShuffleMaskLegal(newMask, scaleVT);
					}
					if (legalMask)
					{
						sv0 = mDAG.GetBitcast(scaleVT, sv0);
						sv1 = mDAG.GetBitcast(scaleVT, sv1);
						return mDAG.GetBitcast(type, mDAG.GetVectorShuffle(scaleVT, n, sv0, sv1, newMask));
					}
				}
			}
		}
		// Match shuffles of bitcasts, so long as the mask can be treated as the
		// larger type.
		let v = CombineShuffleOfBitcast(svn, mDAG, mTLI, mLegalOperations);
		if (v.IsValid)
			return v;
		// Compute the combined shuffle mask for a shuffle with SV0 as the first
		// operand, and SV1 as the second operand.
		// i.e. Merge SVN(OtherSVN, N1) -> shuffle(SV0, SV1, Mask) iff Commute = false
		//      Merge SVN(N1, OtherSVN) -> shuffle(SV0, SV1, Mask') iff Commute = true
		bool MergeInnerShuffle(bool commute, ShuffleVectorSDNode svn, ShuffleVectorSDNode otherSVN, SDValue n1, TargetLowering tli, ref SDValue sv0, ref SDValue sv1, List<int32> mask)
		{
			// Don't try to fold splats; they're likely to simplify somehow, or they
			// might be free.
			if (otherSVN.IsSplat)
				return false;
			sv0 = sv1 = default;
			mask.Clear();
			for (int i = 0; i != numElts; i++)
			{
				var idx = svn.Mask[i];
				if (idx < 0)
				{
					// Propagate Undef.
					mask.Add(idx);
					continue;
				}
				if (commute)
					idx = (int32)((idx < numElts) ? (idx + numElts) : (idx - numElts));
				SDValue currentVec = default;
				if (idx < numElts)
				{
					// This shuffle index refers to the inner shuffle N0. Lookup the inner
					// shuffle mask to identify which vector is actually referenced.
					idx = otherSVN.Mask[idx];
					if (idx < 0)
					{
						// Propagate Undef.
						mask.Add(idx);
						continue;
					}
					currentVec = (idx < numElts) ? otherSVN[0] : otherSVN[1];
				}
				else
				{
					// This shuffle index references an element within N1.
					currentVec = n1;
				}
				// Simple case where 'CurrentVec' is UNDEF.
				if (currentVec.IsUndef)
				{
					mask.Add(-1);
					continue;
				}
				// Canonicalize the shuffle index. We don't know yet if CurrentVec
				// will be the first or second operand of the combined shuffle.
				idx = (int32)(idx % numElts);
				if ((sv0.mNode == null) || (sv0 == currentVec))
				{
					// Ok. CurrentVec is the left hand side.
					// Update the mask accordingly.
					sv0 = currentVec;
					mask.Add(idx);
					continue;
				}
				if ((sv1.mNode == null) || (sv1 == currentVec))
				{
					// Ok. CurrentVec is the right hand side.
					// Update the mask accordingly.
					sv1 = currentVec;
					mask.Add((int32)(idx + numElts));
					continue;
				}
				// Last chance - see if the vector is another shuffle and if it
				// uses one of the existing candidate shuffle ops.
				if (let currentSVN = currentVec.mNode as ShuffleVectorSDNode)
				{
					var innerIdx = currentSVN.Mask[idx];
					if (innerIdx < 0)
					{
						mask.Add(-1);
						continue;
					}
					let innerVec = (innerIdx < numElts) ? currentSVN[0] : currentSVN[1];
					if (innerVec.IsUndef)
					{
						mask.Add(-1);
						continue;
					}
					innerIdx %= (int32)numElts;
					if (innerVec == sv0)
					{
						mask.Add(innerIdx);
						continue;
					}
					if (innerVec == sv1)
					{
						mask.Add((int32)(innerIdx + numElts));
						continue;
					}
				}
				// Bail out if we cannot convert the shuffle pair into a single shuffle.
				return false;
			}
			if (Algorithms.AllOf(mask, scope (m) => m < 0))
				return true;
			// Avoid introducing shuffles with illegal mask.
			//   shuffle(shuffle(A, B, M0), C, M1) -> shuffle(A, B, M2)
			//   shuffle(shuffle(A, B, M0), C, M1) -> shuffle(A, C, M2)
			//   shuffle(shuffle(A, B, M0), C, M1) -> shuffle(B, C, M2)
			//   shuffle(shuffle(A, B, M0), C, M1) -> shuffle(B, A, M2)
			//   shuffle(shuffle(A, B, M0), C, M1) -> shuffle(C, A, M2)
			//   shuffle(shuffle(A, B, M0), C, M1) -> shuffle(C, B, M2)
			if (tli.IsShuffleMaskLegal(mask, type))
				return true;
			Swap!(sv0, sv1);
			ShuffleVectorSDNode.CommuteMask(mask);
			return tli.IsShuffleMaskLegal(mask, type);
		}
		if ((mLevel < CombineLevel.AfterLegalizeDAG) && mTLI.IsTypeLegal(type))
		{
			// Canonicalize shuffles according to rules:
			//  shuffle(A, shuffle(A, B)) -> shuffle(shuffle(A,B), A)
			//  shuffle(B, shuffle(A, B)) -> shuffle(shuffle(A,B), B)
			//  shuffle(B, shuffle(A, Undef)) -> shuffle(shuffle(A, Undef), B)
			if ((n1.Opcode == ISD.VECTOR_SHUFFLE) && (n0.Opcode != ISD.VECTOR_SHUFFLE))
			{
				// The incoming shuffle must be of the same type as the result of the
				// current shuffle.
				let sv0 = n1.mNode[0];
				let sv1 = n1.mNode[1];
				let hasSameOp0 = n0 == sv0;
				let isSV1Undef = sv1.IsUndef;
				if (hasSameOp0 || isSV1Undef || (n0 == sv1))
					return mDAG.GetCommutedVectorShuffle(svn);
			}
			// Canonicalize splat shuffles to the RHS to improve merging below.
			//  shuffle(splat(A,u), shuffle(C,D)) -> shuffle'(shuffle(C,D), splat(A,u))
			if ((n0.Opcode == ISD.VECTOR_SHUFFLE) && (n1.Opcode == ISD.VECTOR_SHUFFLE) && ((ShuffleVectorSDNode)n0.mNode).IsSplat &&
				!(((ShuffleVectorSDNode)n1.mNode).IsSplat))
				return mDAG.GetCommutedVectorShuffle(svn);
			// Try to fold according to rules:
			//   shuffle(shuffle(A, B, M0), C, M1) -> shuffle(A, B, M2)
			//   shuffle(shuffle(A, B, M0), C, M1) -> shuffle(A, C, M2)
			//   shuffle(shuffle(A, B, M0), C, M1) -> shuffle(B, C, M2)
			// Don't try to fold shuffles with illegal type.
			// Only fold if this shuffle is the only user of the other shuffle.
			// Try matching shuffle(C,shuffle(A,B)) commutted patterns as well.
			for (int i = 0; i != 2; i++)
			{
				if ((n[i].Opcode == ISD.VECTOR_SHUFFLE) && n.IsOnlyUserOf(n[i].mNode))
				{
					// The incoming shuffle must be of the same type as the result of the
					// current shuffle.
					let otherSV = (ShuffleVectorSDNode)n[i].mNode;
					SDValue sv0 = default;
					SDValue sv1 = default;
					let mask = scope List<int32>();
					if (MergeInnerShuffle(i != 0, svn, otherSV, n[1 - i], mTLI, ref sv0, ref sv1, mask))
					{
						// Check if all indices in Mask are Undef. In case, propagate Undef.
						if (Algorithms.AllOf(mask, scope (m) => m < 0))
							return mDAG.GetUndef(type);
						return mDAG.GetVectorShuffle(type, n, sv0.IsValid ? sv0 : mDAG.GetUndef(type), sv1.IsValid ? sv1 : mDAG.GetUndef(type), mask);
					}
				}
			}
			// Merge shuffles through binops if we are able to merge it with at least
			// one other shuffles.
			// shuffle(bop(shuffle(x,y),shuffle(z,w)),undef)
			// shuffle(bop(shuffle(x,y),shuffle(z,w)),bop(shuffle(a,b),shuffle(c,d)))
			int32 srcOpcode = n0.Opcode;
			if (mTLI.IsBinOp(srcOpcode) && n.IsOnlyUserOf(n0.mNode) && (n1.IsUndef || ((srcOpcode == n1.Opcode) && n.IsOnlyUserOf(n1.mNode))))
			{
				// Get binop source ops, or just pass on the undef.
				let op00 = n0[0];
				let op01 = n0[1];
				let op10 = n1.IsUndef ? n1 : n1[0];
				let op11 = n1.IsUndef ? n1 : n1[1];
				// TODO: We might be able to relax the VT check but we don't currently
				// have any isBinOp() that has different result/ops VTs so play safe until
				// we have test coverage.
				if ((op00.Type == type) && (op10.Type == type) && (op01.Type == type) && (op11.Type == type) &&
					((op00.Opcode == ISD.VECTOR_SHUFFLE) || (op10.Opcode == ISD.VECTOR_SHUFFLE) || (op01.Opcode == ISD.VECTOR_SHUFFLE) ||
					(op11.Opcode == ISD.VECTOR_SHUFFLE)))
				{
					bool CanMergeInnerShuffle(ref SDValue sv0, ref SDValue sv1, List<int32> mask, bool leftOp, bool commute)
					{
						let innerN = commute ? n1 : n0;
						var op0 = leftOp ? op00 : op01;
						var op1 = leftOp ? op10 : op11;
						if (commute)
							Swap!(op0, op1);
						// Only accept the merged shuffle if we don't introduce undef elements,
						// or the inner shuffle already contained undef elements.
						let svn0 = op0.mNode as ShuffleVectorSDNode;
						return (svn0 != null) && innerN.mNode.IsOnlyUserOf(svn0) && MergeInnerShuffle(commute, svn, svn0, op1, mTLI, ref sv0, ref sv1, mask) &&
							(Algorithms.AnyOf(svn0.Mask, scope (m) => m < 0) || Algorithms.NoneOf(mask, scope (m) => m < 0));
					}
					// Ensure we don't increase the number of shuffles - we must merge a
					// shuffle from at least one of the LHS and RHS ops.
					var mergedLeft = false;
					SDValue leftSV0 = default;
					SDValue leftSV1 = default;
					let leftMask = scope List<int32>();
					if (CanMergeInnerShuffle(ref leftSV0, ref leftSV1, leftMask, true, false) || CanMergeInnerShuffle(ref leftSV0, ref leftSV1, leftMask, true, true))
						mergedLeft = true;
					else
					{
						leftMask..Clear().AddRange(svn.Mask);
						leftSV0 = op00;
						leftSV1 = op10;
					}
					var mergedRight = false;
					SDValue rightSV0 = default;
					SDValue rightSV1 = default;
					let rightMask = scope List<int32>();
					if (CanMergeInnerShuffle(ref rightSV0, ref rightSV1, rightMask, false, false) ||
						CanMergeInnerShuffle(ref rightSV0, ref rightSV1, rightMask, false, true))
						mergedRight = true;
					else
					{
						rightMask..Clear().AddRange(svn.Mask);
						rightSV0 = op01;
						rightSV1 = op11;
					}
					if (mergedLeft || mergedRight)
					{
						SDLoc loc = n;
						let lhs = mDAG.GetVectorShuffle(type, loc, leftSV0.IsValid ? leftSV0 : mDAG.GetUndef(type), leftSV1.IsValid ? leftSV1 : mDAG.GetUndef(type), leftMask);
						let rhs = mDAG.GetVectorShuffle(type, loc, rightSV0.IsValid ? rightSV0 : mDAG.GetUndef(type), rightSV1.IsValid ?
							rightSV1 : mDAG.GetUndef(type), rightMask);
						return mDAG.GetNode(srcOpcode, loc, type, lhs, rhs);
					}
				}
			}
		}
		let v = FoldShuffleOfConcatUndefs(svn, mDAG);
		if (v.IsValid)
			return v;
		// Match shuffles that can be converted to ISD::ZERO_EXTEND_VECTOR_INREG.
		// Perform this really late, because it could eliminate knowledge
		// of undef elements created by this shuffle.
		if (mLevel < CombineLevel.AfterLegalizeTypes)
		{
			let v = CombineShuffleToZeroExtendVectorInReg(svn, mDAG, mTLI, mLegalOperations);
			if (v.IsValid)
				return v;
		}
		return default;
	}
}
