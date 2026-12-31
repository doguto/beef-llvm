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
	/// Vector shuffle lowering
	/// This is an experimental code path for lowering vector shuffles on x86. It is
	/// designed to handle arbitrary vector shuffles and blends, gracefully
	/// degrading performance as necessary. It works hard to recognize idiomatic
	/// shuffles and lower them to optimal instruction patterns without leaving
	/// a framework that allows reasonably efficient handling of all vector shuffle
	/// patterns.
	/// Checks whether the vector elements referenced by two shuffle masks are
	/// equivalent.
	static bool IsElementEquivalent(int maskSize, SDValue op, SDValue expectedOp, int idx, int expectedIdx)
	{
		var op;
		if (!op.IsValid || !expectedOp.IsValid || (op.Opcode != expectedOp.Opcode))
			return false;
		let type = op.Type;
		let expectedVT = expectedOp.Type;
		// Sources must be vectors and match the mask's element count.
		if (!type.IsVector || !expectedVT.IsVector || (type.Count != maskSize) || (expectedVT.Count != maskSize))
			return false;
		// Exact match.
		if ((idx == expectedIdx) && (op == expectedOp))
			return true;
		switch (op.Opcode)
		{
		case ISD.BUILD_VECTOR:
			return op[idx] == expectedOp[expectedIdx];
		case ISD.BITCAST:
			let src = SDPattern.PeekThroughBitcasts(op);
			let srcVT = src.Type;
			if ((op == expectedOp) && srcVT.IsVector)
			{
				if ((srcVT.ScalarBits % type.ScalarBits) == 0)
				{
					int scale = srcVT.ScalarBits / type.ScalarBits;
					return ((idx % scale) == (expectedIdx % scale)) && IsElementEquivalent(srcVT.Count, src, src, idx / scale, expectedIdx / scale);
				}
				if ((type.ScalarBits % srcVT.ScalarBits) == 0)
				{
					int scale = type.ScalarBits / srcVT.ScalarBits;
					for (int i = 0; i != scale; i++)
					{
						if (!IsElementEquivalent(srcVT.Count, src, src, (idx * scale) + i, (expectedIdx * scale) + i))
							return false;
					}
					return true;
				}
			}
		case ISD.VECTOR_SHUFFLE:
			let svn = (ShuffleVectorSDNode)op.mNode;
			return (op == expectedOp) && (svn.Mask[idx] == svn.Mask[expectedIdx]);
		case X86ISD.VBROADCAST, X86ISD.VBROADCAST_LOAD:
			return op == expectedOp;
		case X86ISD.SUBV_BROADCAST_LOAD:
			if (op == expectedOp)
			{
				let memOp = (MemSDNode)op.mNode;
				let numMemElts = memOp.mMemoryVT.Count;
				return (idx % numMemElts) == (expectedIdx % numMemElts);
			}
		case X86ISD.VPERMI:
			if (op == expectedOp)
			{
				let mask = scope List<int32>();
				X86ShuffleDecode.DecodeVPERMMask(maskSize, (int)op.GetConstantOperand(1), mask);
				let src = op[0];
				return IsElementEquivalent(maskSize, src, src, mask[idx], mask[expectedIdx]);
			}
		case X86ISD.HADD, X86ISD.HSUB, X86ISD.FHADD, X86ISD.FHSUB, X86ISD.PACKSS, X86ISD.PACKUS:
			if ((op == expectedOp) && (op[0] == op[1]))
			{
				let numElts = type.Count;
				int numLanes = type.Bits / 128;
				int numEltsPerLane = numElts / numLanes;
				int numHalfEltsPerLane = numEltsPerLane / 2;
				let sameLane = (idx / numEltsPerLane) == (expectedIdx / numEltsPerLane);
				let sameElt = (idx % numHalfEltsPerLane) == (expectedIdx % numHalfEltsPerLane);
				return sameLane && sameElt;
			}
		}
		return false;
	}

	/// Tiny helper function to identify a no-op mask.
	/// This is a somewhat boring predicate function. It checks whether the mask
	/// array input, which is assumed to be a single-input shuffle mask of the kind
	/// used by the X86 shuffle instructions (not a fully general
	/// ShuffleVectorSDNode mask) requires any shuffles to occur. Both undef and an
	/// in-place shuffle are 'no-op's.
	static bool IsNoopShuffleMask(Span<int32> mask)
	{
		let size = mask.Count;
		for (int i = 0; i < size; i++)
		{
			if ((mask[i] >= 0) && (mask[i] != i))
				return false;
		}
		return true;
	}

	/// Test whether there are elements crossing LaneSizeInBits lanes in this
	/// shuffle mask.
	/// X86 divides up its shuffles into in-lane and cross-lane shuffle operations
	/// and we routinely test for these.
	static bool IsLaneCrossingShuffleMask(int laneSizeInBits, int scalarSizeInBits, Span<int32> mask)
	{
		int laneSize = laneSizeInBits / scalarSizeInBits;
		let size = mask.Count;
		for (int i = 0; i < size; i++)
		{
			if ((mask[i] >= 0) && (((mask[i] % size) / laneSize) != (i / laneSize)))
				return true;
		}
		return false;
	}

	/// Test whether there are elements crossing 128-bit lanes in this
	/// shuffle mask.
	static bool Is128BitLaneCrossingShuffleMask(MVT type, Span<int32> mask) => IsLaneCrossingShuffleMask(128, type.ScalarBits, mask);

	/// Test whether elements in each LaneSizeInBits lane in this shuffle mask come
	/// from multiple lanes - this is different to isLaneCrossingShuffleMask to
	/// better support 'repeated mask + lane permute' style shuffles.
	static bool IsMultiLaneShuffleMask(int laneSizeInBits, int scalarSizeInBits, Span<int32> mask)
	{
		let numElts = mask.Count;
		int numEltsPerLane = laneSizeInBits / scalarSizeInBits;
		int numLanes = numElts / numEltsPerLane;
		if (numLanes > 1)
		{
			for (int i = 0; i != numLanes; i++)
			{
				int srcLane = -1;
				for (int j = 0; j != numEltsPerLane; j++)
				{
					let m = mask[(i * numEltsPerLane) + j];
					if (m < 0)
						continue;
					int lane = (m % numElts) / numEltsPerLane;
					if ((srcLane >= 0) && (srcLane != lane))
						return true;
					srcLane = lane;
				}
			}
		}
		return false;
	}

	/// Test whether a shuffle mask is equivalent within each sub-lane.
	/// This checks a shuffle mask to see if it is performing the same
	/// lane-relative shuffle in each sub-lane. This trivially implies
	/// that it is also not lane-crossing. It may however involve a blend from the
	/// same lane of a second vector.
	/// The specific repeated shuffle mask is populated in \p RepeatedMask, as it is
	/// non-trivial to compute in the face of undef lanes. The representation is
	/// suitable for use with existing 128-bit shuffles as entries from the second
	/// vector have been remapped to [LaneSize, 2*LaneSize).
	static bool IsRepeatedShuffleMask(int laneSizeInBits, MVT type, Span<int32> mask, List<int32> repeatedMask)
	{
		int laneSize = laneSizeInBits / type.ScalarBits;
		AssignRepeated<int32>(repeatedMask, laneSize, -1);
		let size = mask.Count;
		for (int i = 0; i < size; i++)
		{
			if (mask[i] < 0)
				continue;
			if (((mask[i] % size) / laneSize) != (i / laneSize))
				return false;
			// Ok, handle the in-lane shuffles by detecting if and when they repeat.
			// Adjust second vector indices to start at LaneSize instead of Size.
			int localM = (mask[i] < size) ? (mask[i] % laneSize) : ((mask[i] % laneSize) + laneSize);
			if (repeatedMask[i % laneSize] < 0)
				repeatedMask[i % laneSize] = (.)localM;
			else if (repeatedMask[i % laneSize] != localM)
				return false;
		}
		return true;
	}

	/// Test whether a shuffle mask is equivalent within each 128-bit lane.
	static bool Is128BitLaneRepeatedShuffleMask(MVT type, Span<int32> mask, List<int32> repeatedMask) => IsRepeatedShuffleMask(128, type, mask, repeatedMask);

	static bool Is128BitLaneRepeatedShuffleMask(MVT type, Span<int32> mask)
	{
		let repeatedMask = scope List<int32>();
		return IsRepeatedShuffleMask(128, type, mask, repeatedMask);
	}

	/// Test whether a shuffle mask is equivalent within each 256-bit lane.
	static bool Is256BitLaneRepeatedShuffleMask(MVT type, Span<int32> mask, List<int32> repeatedMask) => IsRepeatedShuffleMask(256, type, mask, repeatedMask);

	/// Test whether a target shuffle mask is equivalent within each sub-lane.
	/// Unlike isRepeatedShuffleMask we must respect cSentinelZero.
	static bool IsRepeatedTargetShuffleMask(int laneSizeInBits, int eltSizeInBits, Span<int32> mask, List<int32> repeatedMask)
	{
		int laneSize = laneSizeInBits / eltSizeInBits;
		AssignRepeated(repeatedMask, laneSize, cSentinelUndef);
		let size = mask.Count;
		for (int i = 0; i < size; i++)
		{
			if (mask[i] == cSentinelUndef)
				continue;
			if (mask[i] == cSentinelZero)
			{
				if (!IsUndefOrZero(repeatedMask[i % laneSize]))
					return false;
				repeatedMask[i % laneSize] = cSentinelZero;
				continue;
			}
			if (((mask[i] % size) / laneSize) != (i / laneSize))
				return false;
			// Handle the in-lane shuffles by detecting if and when they repeat. Adjust
			// later vector indices to start at multiples of LaneSize instead of Size.
			int laneM = mask[i] / size;
			int localM = (mask[i] % laneSize) + (laneM * laneSize);
			if (repeatedMask[i % laneSize] == cSentinelUndef)
				repeatedMask[i % laneSize] = (.)localM;
			else if (repeatedMask[i % laneSize] != localM)
				return false;
		}
		return true;
	}

	/// Test whether a target shuffle mask is equivalent within each sub-lane.
	/// Unlike isRepeatedShuffleMask we must respect cSentinelZero.
	static bool IsRepeatedTargetShuffleMask(int laneSizeInBits, MVT type, Span<int32> mask,
		List<int32> repeatedMask) => IsRepeatedTargetShuffleMask(laneSizeInBits, type.ScalarBits, mask, repeatedMask);

	/// Checks whether a shuffle mask is equivalent to an explicit list of
	/// arguments.
	/// This is a fast way to test a shuffle mask against a fixed pattern:
	///   if (isShuffleEquivalent(Mask, 3, 2, {1, 0})) { ... }
	/// It returns true if the mask is exactly as wide as the argument list, and
	/// each element of the mask is either -1 (signifying undef) or the value given
	/// in the argument.
	static bool IsShuffleEquivalent(Span<int32> mask, Span<int32> expectedMask, SDValue v1 = default, SDValue v2 = default)
	{
		let size = mask.Count;
		if (size != expectedMask.Count)
			return false;
		for (int i = 0; i < size; i++)
		{
			var maskIdx = mask[i];
			var expectedIdx = expectedMask[i];
			if ((0 <= maskIdx) && (maskIdx != expectedIdx))
			{
				let maskV = (maskIdx < size) ? v1 : v2;
				let expectedV = (expectedIdx < size) ? v1 : v2;
				maskIdx = (.)((maskIdx < size) ? maskIdx : (maskIdx - size));
				expectedIdx = (.)((expectedIdx < size) ? expectedIdx : (expectedIdx - size));
				if (!IsElementEquivalent(size, maskV, expectedV, maskIdx, expectedIdx))
					return false;
			}
		}
		return true;
	}

	/// Checks whether a target shuffle mask is equivalent to an explicit pattern.
	/// The masks must be exactly the same width.
	/// If an element in Mask matches cSentinelUndef (-1) then the corresponding
	/// value in ExpectedMask is always accepted. Otherwise the indices must match.
	/// cSentinelZero is accepted as a valid negative index but must match in
	/// both, or via a known bits test.
	static bool IsTargetShuffleEquivalent(MVT type, Span<int32> mask, Span<int32> expectedMask, SelectionDAG dag, SDValue v1 = default, SDValue v2 = default)
	{
		var v1;
		var v2;
		let size = mask.Count;
		if (size != expectedMask.Count)
			return false;
		// Check for out-of-range target shuffle mask indices.
		if (!IsUndefOrZeroOrInRange(mask, 0, 2 * size))
			return false;
		// Don't use V1/V2 if they're not the same size as the shuffle mask type.
		if (v1.IsValid && ((v1.Bits != type.Bits) || !v1.Type.IsVector))
			v1 = default;
		if (v2.IsValid && ((v2.Bits != type.Bits) || !v2.Type.IsVector))
			v2 = default;
		var zeroV1 = APInt.Zero(size);
		var zeroV2 = APInt.Zero(size);
		for (int i = 0; i < size; i++)
		{
			var maskIdx = mask[i];
			var expectedIdx = expectedMask[i];
			if ((maskIdx == cSentinelUndef) || (maskIdx == expectedIdx))
				continue;
			// If we failed to match an expected cSentinelZero then early out.
			if (expectedIdx < 0)
				return false;
			if (maskIdx == cSentinelZero)
			{
				// If we need this expected index to be a zero element, then update the
				// relevant zero mask and perform the known bits at the end to minimize
				// repeated computes.
				let expectedV = (expectedIdx < size) ? v1 : v2;
				if (expectedV.IsValid && (size == expectedV.Type.Count))
				{
					int bitIdx = (expectedIdx < size) ? expectedIdx : (expectedIdx - size);
					if (expectedIdx < size)
						zeroV1.SetBit(bitIdx);
					else
						zeroV2.SetBit(bitIdx);
					continue;
				}
			}
			if (maskIdx >= 0)
			{
				let maskV = (maskIdx < size) ? v1 : v2;
				let expectedV = (expectedIdx < size) ? v1 : v2;
				maskIdx = (.)((maskIdx < size) ? maskIdx : (maskIdx - size));
				expectedIdx = (.)((expectedIdx < size) ? expectedIdx : (expectedIdx - size));
				if (IsElementEquivalent(size, maskV, expectedV, maskIdx, expectedIdx))
					continue;
			}
			return false;
		}
		return (zeroV1.IsZero || dag.MaskedVectorIsZero(v1, zeroV1)) && (zeroV2.IsZero || dag.MaskedVectorIsZero(v2, zeroV2));
	}

	/// Check if the shuffle mask is suitable for the AVX vpunpcklwd or vpunpckhwd
	/// instructions.
	static bool IsUnpackWdShuffleMask(Span<int32> mask, MVT type, SelectionDAG dag)
	{
		if ((type != MVT.v8i32) && (type != MVT.v8f32))
			return false;
		let unpcklwd = scope List<int32>();
		CreateUnpackShuffleMask(MVT.v8i16, unpcklwd, true, false);
		let unpckhwd = scope List<int32>();
		CreateUnpackShuffleMask(MVT.v8i16, unpckhwd, false, false);
		let isUnpackwdMask = IsTargetShuffleEquivalent(type, mask, unpcklwd, dag) || IsTargetShuffleEquivalent(type, mask, unpckhwd, dag);
		return isUnpackwdMask;
	}

	static bool Is128BitUnpackShuffleMask(Span<int32> mask, SelectionDAG dag)
	{
		// Create 128-bit vector type based on mask size.
		let eltVT = MVT.Integer(128 / mask.Count);
		let type = MVT.Vector(eltVT, mask.Count);
		// We can't assume a canonical shuffle mask, so try the commuted version too.
		let commutedMask = scope List<int32>(mask);
		ShuffleVectorSDNode.CommuteMask(commutedMask);
		// Match any of unary/binary or low/high.
		for (int i = 0; i != 4; i++)
		{
			let unpackMask = scope List<int32>();
			CreateUnpackShuffleMask(type, unpackMask, ((i >> 1) % 2) != 0, (i % 2) != 0);
			if (IsTargetShuffleEquivalent(type, mask, unpackMask, dag) || IsTargetShuffleEquivalent(type, commutedMask, unpackMask, dag))
				return true;
		}
		return false;
	}

	/// Return true if a shuffle mask chooses elements identically in its top and
	/// bottom halves. For example, any splat mask has the same top and bottom
	/// halves. If an element is undefined in only one half of the mask, the halves
	/// are not considered identical.
	static bool HasIdenticalHalvesShuffleMask(Span<int32> mask)
	{
		int halfSize = mask.Count / 2;
		for (int i = 0; i != halfSize; i++)
		{
			if (mask[i] != mask[i + halfSize])
				return false;
		}
		return true;
	}

	/// Get a 4-lane 8-bit shuffle immediate for a mask.
	/// This helper function produces an 8-bit shuffle immediate corresponding to
	/// the ubiquitous shuffle encoding scheme used in x86 instructions for
	/// shuffling 4 lanes. It can be used with most of the PSHUF instructions for
	/// example.
	/// NB: We rely heavily on "undef" masks preserving the input lane.
	static int GetV4X86ShuffleImm(Span<int32> mask)
	{
		// If the mask only uses one non-undef element, then fully 'splat' it to
		// improve later broadcast matching.
		int firstIndex = FindIf(mask, scope (m) => m >= 0);
		let firstElt = mask[firstIndex];
		if (AllOf(mask, scope (m) => (m < 0) || (m == firstElt)))
			return (((firstElt << 6) | (firstElt << 4)) | (firstElt << 2)) | firstElt;
		int imm = 0;
		imm |= ((mask[0] < 0) ? 0 : mask[0]) << 0;
		imm |= ((mask[1] < 0) ? 1 : mask[1]) << 2;
		imm |= ((mask[2] < 0) ? 2 : mask[2]) << 4;
		imm |= ((mask[3] < 0) ? 3 : mask[3]) << 6;
		return imm;
	}

	static SDValue GetV4X86ShuffleImm8ForMask(Span<int32> mask, SDLoc loc, SelectionDAG dag) => dag.GetTargetConstant((uint64)GetV4X86ShuffleImm(mask), loc,
		MVT.i8);

	/// Canonicalize SHUFPD mask to improve chances of further folding.
	/// Mask elements are assumed to be -1, 0 or 1 to match the SHUFPD lo/hi pattern.
	static int GetSHUFPDImm(Span<int32> mask)
	{
		// If the mask only uses one non-undef element, then fully 'splat' it to
		// improve later broadcast matching.
		int firstIndex = FindIf(mask, scope (m) => m >= 0);
		let firstElt = mask[firstIndex];
		if (AllOf(mask, scope (m) => (m < 0) || (m == firstElt)) && (CountIf(mask, scope (m) => m == firstElt) > 1))
		{
			int imm = 0;
			let e = mask.Count;
			for (int i = 0; i != e; i++)
				imm |= firstElt << i;
			return imm;
		}
		// Attempt to keep any undef elements in place to improve chances of the
		// shuffle becoming a (commutative) blend.
		int imm = 0;
		let e = mask.Count;
		for (int i = 0; i != e; i++)
			imm |= ((mask[i] < 0) ? (i & 1) : mask[i]) << i;
		return imm;
	}

	static SDValue GetSHUFPDImmForMask(Span<int32> mask, SDLoc loc, SelectionDAG dag) => dag.GetTargetConstant((uint64)GetSHUFPDImm(mask), loc, MVT.i8);

	/// The Shuffle result is as follow:
	/// 0*a[0]0*a[1]...0*a[n] , n >=0 where a[] elements in a ascending order.
	/// Each Zeroable's element correspond to a particular Mask's element.
	/// As described in computeZeroableShuffleElements function.
	/// The function looks for a sub-mask that the nonzero elements are in
	/// increasing order. If such sub-mask exist. The function returns true.
	static bool IsNonZeroElementsInOrder(APInt zeroable, Span<int32> mask, EVT vectorType, ref bool isZeroSideLeft)
	{
		int nextElement = -1;
		// Check if the Mask's nonzero elements are in increasing order.
		for (int i < mask.Count)
		{
			// Checks if the mask's zeros elements are built from only zeros.
			if (mask[i] < 0)
				return false;
			if (zeroable[i])
				continue;
			// Find the lowest non zero element
			if (nextElement < 0)
			{
				nextElement = (mask[i] != 0) ? vectorType.Count : 0;
				isZeroSideLeft = nextElement != 0;
			}
			// Exit if the mask's non zero elements are not in increasing order.
			if (nextElement != mask[i])
				return false;
			nextElement++;
		}
		return true;
	}

	/// Try to lower a shuffle with a single PSHUFB of V1 or V2.
	static SDValue LowerShuffleWithPSHUFB(SDLoc loc, MVT type, Span<int32> mask, SDValue v1, SDValue v2, APInt zeroable, X86Subtarget subtarget, SelectionDAG dag)
	{
		let size = mask.Count;
		int laneSize = 128 / type.ScalarBits;
		int numBytes = type.Bits / 8;
		int numEltBytes = type.ScalarBits / 8;
		let pshufbMask = scope List<SDValue>()..Resize(numBytes);
		// Sign bit set in i8 mask means zero element.
		let zeroMask = dag.GetConstant(0x80, loc, MVT.i8);
		SDValue v = default;
		for (int i = 0; i < numBytes; i++)
		{
			var m = mask[i / numEltBytes];
			if (m < 0)
			{
				pshufbMask[i] = dag.GetUndef(MVT.i8);
				continue;
			}
			if (zeroable[i / numEltBytes])
			{
				pshufbMask[i] = zeroMask;
				continue;
			}
			// We can only use a single input of V1 or V2.
			let srcV = (m >= size) ? v2 : v1;
			if (v.IsValid && (v != srcV))
				return default;
			v = srcV;
			m %= (.)size;
			// PSHUFB can't cross lanes, ensure this doesn't happen.
			if ((m / laneSize) != ((i / numEltBytes) / laneSize))
				return default;
			m = (.)(m % laneSize);
			m = (.)((m * numEltBytes) + (i % numEltBytes));
			pshufbMask[i] = dag.GetConstant((uint64)m, loc, MVT.i8);
		}
		let i8vt = MVT.Vector(MVT.i8, numBytes);
		return dag.GetBitcast(type, dag.GetNode(X86ISD.PSHUFB, loc, i8vt, dag.GetBitcast(i8vt, v), dag.GetBuildVector(i8vt, loc, pshufbMask)));
	}

	/// X86 has dedicated shuffle that can be lowered to VEXPAND
	static SDValue LowerShuffleWithEXPAND(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, APInt zeroable, X86Subtarget subtarget, SelectionDAG dag)
	{
		var isLeftZeroSide = true;
		if (!IsNonZeroElementsInOrder(zeroable, mask, v1.Type, ref isLeftZeroSide))
			return default;
		int vexpandMask = (int)(~zeroable).ZExtValue;
		let integerType = MVT.Integer(Math.Max(type.Count, 8));
		let maskNode = dag.GetConstant((uint64)vexpandMask, loc, integerType);
		let numElts = type.Count;
		let vMask = GetMaskNode(maskNode, MVT.Vector(MVT.i1, numElts), subtarget, dag, loc);
		let zeroVector = GetZeroVector(type, subtarget, dag, loc);
		let expandedVector = isLeftZeroSide ? v2 : v1;
		return dag.GetNode(X86ISD.EXPAND, loc, type, expandedVector, zeroVector, vMask);
	}

	static bool MatchShuffleWithUNPCK(MVT type, ref SDValue v1, ref SDValue v2, ref int32 unpackOpcode, bool isUnary, Span<int32> targetMask, SDLoc loc,
		SelectionDAG dag, X86Subtarget subtarget)
	{
		let numElts = type.Count;
		var undef1 = true;
		var undef2 = true;
		var zero1 = true;
		var zero2 = true;
		for (int i = 0; i != numElts; i += 2)
		{
			let m1 = targetMask[i + 0];
			let m2 = targetMask[i + 1];
			undef1 &= cSentinelUndef == m1;
			undef2 &= cSentinelUndef == m2;
			zero1 &= IsUndefOrZero(m1);
			zero2 &= IsUndefOrZero(m2);
		}
		// Attempt to match the target mask against the unpack lo/hi mask patterns.
		let unpckl = scope List<int32>();
		let unpckh = scope List<int32>();
		CreateUnpackShuffleMask(type, unpckl, true, isUnary);
		if (IsTargetShuffleEquivalent(type, targetMask, unpckl, dag, v1, isUnary ? v1 : v2))
		{
			unpackOpcode = X86ISD.UNPCKL;
			v2 = undef2 ? dag.GetUndef(type) : (isUnary ? v1 : v2);
			v1 = undef1 ? dag.GetUndef(type) : v1;
			return true;
		}
		CreateUnpackShuffleMask(type, unpckh, false, isUnary);
		if (IsTargetShuffleEquivalent(type, targetMask, unpckh, dag, v1, isUnary ? v1 : v2))
		{
			unpackOpcode = X86ISD.UNPCKH;
			v2 = undef2 ? dag.GetUndef(type) : (isUnary ? v1 : v2);
			v1 = undef1 ? dag.GetUndef(type) : v1;
			return true;
		}
		// If an unary shuffle, attempt to match as an unpack lo/hi with zero.
		if (isUnary && (zero1 || zero2))
		{
			// Don't bother if we can blend instead.
			if ((subtarget.HasSSE41 || (type == MVT.v2i64) || (type == MVT.v2f64)) && IsSequentialOrUndefOrZeroInRange(targetMask, 0, numElts, 0))
				return false;
			var matchLo = true;
			var matchHi = true;
			for (int i = 0; (i != numElts) && (matchLo || matchHi); i++)
			{
				let m = targetMask[i];
				// Ignore if the input is known to be zero or the index is undef.
				if ((((i & 1) == 0) && zero1) || (((i & 1) == 1) && zero2) || (m == cSentinelUndef))
					continue;
				matchLo &= m == unpckl[i];
				matchHi &= m == unpckh[i];
			}
			if (matchLo || matchHi)
			{
				unpackOpcode = matchLo ? X86ISD.UNPCKL : X86ISD.UNPCKH;
				v2 = zero2 ? GetZeroVector(type, subtarget, dag, loc) : v1;
				v1 = zero1 ? GetZeroVector(type, subtarget, dag, loc) : v1;
				return true;
			}
		}
		// If a binary shuffle, commute and try again.
		if (!isUnary)
		{
			ShuffleVectorSDNode.CommuteMask(unpckl);
			if (IsTargetShuffleEquivalent(type, targetMask, unpckl, dag))
			{
				unpackOpcode = X86ISD.UNPCKL;
				Swap!(v1, v2);
				return true;
			}
			ShuffleVectorSDNode.CommuteMask(unpckh);
			if (IsTargetShuffleEquivalent(type, targetMask, unpckh, dag))
			{
				unpackOpcode = X86ISD.UNPCKH;
				Swap!(v1, v2);
				return true;
			}
		}
		return false;
	}

	/// X86 has dedicated unpack instructions that can handle specific blend
	/// operations: UNPCKH and UNPCKL.
	static SDValue LowerShuffleWithUNPCK(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, SelectionDAG dag)
	{
		let unpckl = scope List<int32>();
		CreateUnpackShuffleMask(type, unpckl, true, false);
		if (IsShuffleEquivalent(mask, unpckl, v1, v2))
			return dag.GetNode(X86ISD.UNPCKL, loc, type, v1, v2);
		let unpckh = scope List<int32>();
		CreateUnpackShuffleMask(type, unpckh, false, false);
		if (IsShuffleEquivalent(mask, unpckh, v1, v2))
			return dag.GetNode(X86ISD.UNPCKH, loc, type, v1, v2);
		// Commute and try again.
		ShuffleVectorSDNode.CommuteMask(unpckl);
		if (IsShuffleEquivalent(mask, unpckl, v1, v2))
			return dag.GetNode(X86ISD.UNPCKL, loc, type, v2, v1);
		ShuffleVectorSDNode.CommuteMask(unpckh);
		if (IsShuffleEquivalent(mask, unpckh, v1, v2))
			return dag.GetNode(X86ISD.UNPCKH, loc, type, v2, v1);
		return default;
	}

	/// Check if the mask can be mapped to a preliminary shuffle (vperm 64-bit)
	/// followed by unpack 256-bit.
	static SDValue LowerShuffleWithUNPCK256(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, SelectionDAG dag)
	{
		var v1;
		let unpckl = scope List<int32>();
		let unpckh = scope List<int32>();
		CreateSplat2ShuffleMask(type, unpckl, true);
		CreateSplat2ShuffleMask(type, unpckh, false);
		int32 unpackOpcode = 0;
		if (IsShuffleEquivalent(mask, unpckl, v1, v2))
			unpackOpcode = X86ISD.UNPCKL;
		else if (IsShuffleEquivalent(mask, unpckh, v1, v2))
			unpackOpcode = X86ISD.UNPCKH;
		else
			return default;
		// This is a "natural" unpack operation (rather than the 128-bit sectored
		// operation implemented by AVX). We need to rearrange 64-bit chunks of the
		// input in order to use the x86 instruction.
		v1 = dag.GetVectorShuffle(MVT.v4f64, loc, dag.GetBitcast(MVT.v4f64, v1), dag.GetUndef(MVT.v4f64), int32[?](0, 2, 1, 3));
		v1 = dag.GetBitcast(type, v1);
		return dag.GetNode(unpackOpcode, loc, type, v1, v1);
	}

	/// Check if the mask can be mapped to a TRUNCATE or VTRUNC, truncating the
	/// source into the lower elements and zeroing the upper elements.
	static bool MatchShuffleAsVTRUNC(ref MVT srcVT, ref MVT dstVT, MVT type, Span<int32> mask, APInt zeroable, X86Subtarget subtarget)
	{
		if (!type.Is512BitVector && !subtarget.HasVLX)
			return false;
		let numElts = mask.Count;
		int eltSizeInBits = type.ScalarBits;
		int maxScale = 64 / eltSizeInBits;
		for (int scale = 2; scale <= maxScale; scale += scale)
		{
			int srcEltBits = eltSizeInBits * scale;
			if ((srcEltBits < 32) && !subtarget.HasBWI)
				continue;
			int numSrcElts = numElts / scale;
			if (!IsSequentialOrUndefInRange(mask, 0, numSrcElts, 0, scale))
				continue;
			int upperElts = numElts - numSrcElts;
			if (!(zeroable.Extract(upperElts, numSrcElts).IsAllOnes))
				continue;
			srcVT = MVT.Integer(eltSizeInBits * scale);
			srcVT = MVT.Vector(srcVT, numSrcElts);
			dstVT = MVT.Integer(eltSizeInBits);
			if ((numSrcElts * eltSizeInBits) >= 128)
			{
				// ISD::TRUNCATE
				dstVT = MVT.Vector(dstVT, numSrcElts);
			}
			else
			{
				// X86ISD::VTRUNC
				dstVT = MVT.Vector(dstVT, 128 / eltSizeInBits);
			}
			return true;
		}
		return false;
	}

	/// Helper to create TRUNCATE/VTRUNC nodes, optionally with zero/undef upper
	/// element padding to the final DstVT.
	static SDValue GetAVX512TruncNode(SDLoc loc, MVT dstVT, SDValue src, X86Subtarget subtarget, SelectionDAG dag, bool zeroUppers)
	{
		let srcVT = src.SimpleType;
		let dstSVT = dstVT.Scalar;
		let numDstElts = dstVT.Count;
		let numSrcElts = srcVT.Count;
		int dstEltSizeInBits = dstVT.ScalarBits;
		if (!dag.mTLI.IsTypeLegal(srcVT))
			return default;
		// Perform a direct ISD::TRUNCATE if possible.
		if (numSrcElts == numDstElts)
			return dag.GetNode(ISD.TRUNCATE, loc, dstVT, src);
		if (numSrcElts > numDstElts)
		{
			let truncVT = MVT.Vector(dstSVT, numSrcElts);
			let trunc = dag.GetNode(ISD.TRUNCATE, loc, truncVT, src);
			return ExtractSubVector(trunc, 0, dag, loc, dstVT.Bits);
		}
		if ((numSrcElts * dstEltSizeInBits) >= 128)
		{
			let truncVT = MVT.Vector(dstSVT, numSrcElts);
			let trunc = dag.GetNode(ISD.TRUNCATE, loc, truncVT, src);
			return WidenSubVector(trunc, zeroUppers, subtarget, dag, loc, dstVT.Bits);
		}
		// Non-VLX targets must truncate from a 512-bit type, so we need to
		// widen, truncate and then possibly extract the original subvector.
		if (!subtarget.HasVLX && !srcVT.Is512BitVector)
		{
			let newSrc = WidenSubVector(src, zeroUppers, subtarget, dag, loc, 512);
			return GetAVX512TruncNode(loc, dstVT, newSrc, subtarget, dag, zeroUppers);
		}
		// Fallback to a X86ISD::VTRUNC, padding if necessary.
		let truncVT = MVT.Vector(dstSVT, 128 / dstEltSizeInBits);
		var trunc = dag.GetNode(X86ISD.VTRUNC, loc, truncVT, src);
		if (dstVT != truncVT)
			trunc = WidenSubVector(trunc, zeroUppers, subtarget, dag, loc, dstVT.Bits);
		return trunc;
	}

	/// Try to lower trunc+vector_shuffle to a vpmovdb or a vpmovdw instruction.
	/// An example is the following:
	/// t0: ch = EntryToken
	///           t2: v4i64,ch = CopyFromReg t0, Register:v4i64 %0
	///         t25: v4i32 = truncate t2
	///       t41: v8i16 = bitcast t25
	///       t21: v8i16 = BUILD_VECTOR undef:i16, undef:i16, undef:i16, undef:i16,
	///       Constant:i16<0>, Constant:i16<0>, Constant:i16<0>, Constant:i16<0>
	///     t51: v8i16 = vector_shuffle<0,2,4,6,12,13,14,15> t41, t21
	///   t18: v2i64 = bitcast t51
	/// One can just use a single vpmovdw instruction, without avx512vl we need to
	/// use the zmm variant and extract the lower subvector, padding with zeroes.
	/// TODO: Merge with lowerShuffleAsVTRUNC.
	static SDValue LowerShuffleWithVPMOV(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, APInt zeroable, X86Subtarget subtarget, SelectionDAG dag)
	{
		if (!subtarget.HasAVX512)
			return default;
		let numElts = type.Count;
		int eltSizeInBits = type.ScalarBits;
		int maxScale = 64 / eltSizeInBits;
		for (int scale = 2; scale <= maxScale; scale += scale)
		{
			int srcEltBits = eltSizeInBits * scale;
			int numSrcElts = numElts / scale;
			int upperElts = numElts - numSrcElts;
			if (!IsSequentialOrUndefInRange(mask, 0, numSrcElts, 0, scale) || !(zeroable.Extract(upperElts, numSrcElts).IsAllOnes))
				continue;
			// Attempt to find a matching source truncation, but as a fall back VLX
			// cases can use the VPMOV directly.
			var src = SDPattern.PeekThroughBitcasts(v1);
			if ((src.Opcode == ISD.TRUNCATE) && (src.ScalarBits == srcEltBits))
				src = src[0];
			else if (subtarget.HasVLX)
			{
				let srcSVT = MVT.Integer(srcEltBits);
				let srcVT = MVT.Vector(srcSVT, numSrcElts);
				src = dag.GetBitcast(srcVT, src);
				// Don't do this if PACKSS/PACKUS could perform it cheaper.
				if ((scale == 2) && ((dag.ComputeNumSignBits(src) > eltSizeInBits) || (dag.ComputeKnownBits(src).CountMinLeadingZeros >= eltSizeInBits)))
					return default;
			}
			else
				return default;
			// VPMOVWB is only available with avx512bw.
			if (!subtarget.HasBWI && (src.ScalarBits < 32))
				return default;
			let undefUppers = IsUndefInRange(mask, numSrcElts, upperElts);
			return GetAVX512TruncNode(loc, type, src, subtarget, dag, !undefUppers);
		}
		return default;
	}

	/// Attempt to match binary shuffle patterns as a truncate.
	static SDValue LowerShuffleAsVTRUNC(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, APInt zeroable, X86Subtarget subtarget, SelectionDAG dag)
	{
		if (!subtarget.HasAVX512 || (type.Is256BitVector && !subtarget.UseAVX512Regs))
			return default;
		let numElts = type.Count;
		int eltSizeInBits = type.ScalarBits;
		int maxScale = 64 / eltSizeInBits;
		for (int scale = 2; scale <= maxScale; scale += scale)
		{
			// TODO: Support non-BWI VPMOVWB truncations?
			int srcEltBits = eltSizeInBits * scale;
			if ((srcEltBits < 32) && !subtarget.HasBWI)
				continue;
			// Match shuffle <Ofs,Ofs+Scale,Ofs+2*Scale,..,undef_or_zero,undef_or_zero>
			// Bail if the V2 elements are undef.
			int numHalfSrcElts = numElts / scale;
			int numSrcElts = 2 * numHalfSrcElts;
			for (int offset = 0; offset != scale; offset++)
			{
				if (!IsSequentialOrUndefInRange(mask, 0, numSrcElts, offset, scale) || IsUndefInRange(mask, numHalfSrcElts, numHalfSrcElts))
					continue;
				// The elements beyond the truncation must be undef/zero.
				int upperElts = numElts - numSrcElts;
				if ((upperElts > 0) && !(zeroable.Extract(upperElts, numSrcElts).IsAllOnes))
					continue;
				let undefUppers = (upperElts > 0) && IsUndefInRange(mask, numSrcElts, upperElts);
				// As we're using both sources then we need to concat them together
				// and truncate from the double-sized src.
				let concatVT = type.DoubleCount;
				// For offset truncations, ensure that the concat is cheap.
				var src = CombineConcatVectorOps(loc, concatVT, SDValue[?](v1, v2), dag, subtarget, 0);
				if (!src.IsValid)
				{
					if (offset != 0)
						continue;
					src = dag.GetNode(ISD.CONCAT_VECTORS, loc, concatVT, v1, v2);
				}
				let srcSVT = MVT.Integer(srcEltBits);
				let srcVT = MVT.Vector(srcSVT, numSrcElts);
				src = dag.GetBitcast(srcVT, src);
				// Shift the offset'd elements into place for the truncation.
				// TODO: Use getTargetVShiftByConstNode.
				if (offset != 0)
					src = dag.GetNode(X86ISD.VSRLI, loc, srcVT, src, dag.GetTargetConstant((uint64)(offset * eltSizeInBits), loc, MVT.i8));
				return GetAVX512TruncNode(loc, type, src, subtarget, dag, !undefUppers);
			}
		}
		return default;
	}

	/// Check whether a compaction lowering can be done by dropping even/odd
	/// elements and compute how many times even/odd elements must be dropped.
	/// This handles shuffles which take every Nth element where N is a power of
	/// two. Example shuffle masks:
	/// (even)
	///  N = 1:  0,  2,  4,  6,  8, 10, 12, 14,  0,  2,  4,  6,  8, 10, 12, 14
	///  N = 1:  0,  2,  4,  6,  8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30
	///  N = 2:  0,  4,  8, 12,  0,  4,  8, 12,  0,  4,  8, 12,  0,  4,  8, 12
	///  N = 2:  0,  4,  8, 12, 16, 20, 24, 28,  0,  4,  8, 12, 16, 20, 24, 28
	///  N = 3:  0,  8,  0,  8,  0,  8,  0,  8,  0,  8,  0,  8,  0,  8,  0,  8
	///  N = 3:  0,  8, 16, 24,  0,  8, 16, 24,  0,  8, 16, 24,  0,  8, 16, 24
	/// (odd)
	///  N = 1:  1,  3,  5,  7,  9, 11, 13, 15,  0,  2,  4,  6,  8, 10, 12, 14
	///  N = 1:  1,  3,  5,  7,  9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31
	/// Any of these lanes can of course be undef.
	/// This routine only supports N <= 3.
	/// FIXME: Evaluate whether either AVX or AVX-512 have any opportunities here
	/// for larger N.
	/// \returns N above, or the number of times even/odd elements must be dropped
	/// if there is such a number. Otherwise returns zero.
	static int CanLowerByDroppingElements(Span<int32> mask, bool matchEven, bool isSingleInput)
	{
		// The modulus for the shuffle vector entries is based on whether this is
		// a single input or not.
		int shuffleModulus = mask.Count * (isSingleInput ? 1 : 2);
		uint64 modMask = ((uint64)shuffleModulus) - 1;
		int offset = matchEven ? 0 : 1;
		// We track whether the input is viable for all power-of-2 strides 2^1, 2^2,
		// and 2^3 simultaneously. This is because we may have ambiguity with
		// partially undef inputs.
		bool[?] viableForN = .(true, true, true);
		let e = mask.Count;
		for (int i = 0; i < e; i++)
		{
			// Ignore undef lanes, we'll optimistically collapse them to the pattern we
			// want.
			if (mask[i] < 0)
				continue;
			var isAnyViable = false;
			for (int j = 0; j != viableForN.Count; j++)
			{
				if (viableForN[j])
				{
					uint64 n = (uint64)(j + 1);
					// The shuffle mask must be equal to (i * 2^N) % M.
					if (((uint64)(mask[i] - offset)) == ((((uint64)i) << n) & modMask))
						isAnyViable = true;
					else
						viableForN[j] = false;
				}
			}
			// Early exit if we exhaust the possible powers of two.
			if (!isAnyViable)
				break;
		}
		for (int j = 0; j != viableForN.Count; j++)
		{
			if (viableForN[j])
				return j + 1;
		}
		// Return 0 as there is no viable power of two.
		return 0;
	}

	/// X86 has dedicated pack instructions that can handle specific truncation
	/// operations: PACKSS and PACKUS.
	/// Checks for compaction shuffle masks if MaxStages > 1.
	/// TODO: Add support for matching multiple PACKSS/PACKUS stages.
	static bool MatchShuffleWithPACK(MVT type, ref MVT srcVT, ref SDValue v1, ref SDValue v2, ref int32 packOpcode, Span<int32> targetMask, SelectionDAG dag,
		X86Subtarget subtarget, int maxStages = 1)
	{
		let numElts = type.Count;
		int bitSize = type.ScalarBits;
		bool MatchPACK(SDValue n1, SDValue n2, MVT packVT)
		{
			var n2;
			var n1;
			int numSrcBits = packVT.ScalarBits;
			int numPackedBits = numSrcBits - bitSize;
			n1 = SDPattern.PeekThroughBitcasts(n1);
			n2 = SDPattern.PeekThroughBitcasts(n2);
			int numBits1 = n1.ScalarBits;
			int numBits2 = n2.ScalarBits;
			let isZero1 = SDPattern.IsNullOrNullSplat(n1, false);
			let isZero2 = SDPattern.IsNullOrNullSplat(n2, false);
			if ((!n1.IsUndef && !isZero1 && (numBits1 != numSrcBits)) || (!n2.IsUndef && !isZero2 && (numBits2 != numSrcBits)))
				return false;
			if (subtarget.HasSSE41 || (bitSize == 8))
			{
				let zeroMask = APInt.HighBitsSet(numSrcBits, numPackedBits);
				if ((n1.IsUndef || isZero1 || dag.MaskedValueIsZero(n1, zeroMask)) && (n2.IsUndef || isZero2 || dag.MaskedValueIsZero(n2, zeroMask)))
				{
					v1 = n1;
					v2 = n2;
					srcVT = packVT;
					packOpcode = X86ISD.PACKUS;
					return true;
				}
			}
			let isAllOnes1 = SDPattern.IsAllOnesOrAllOnesSplat(n1, false);
			let isAllOnes2 = SDPattern.IsAllOnesOrAllOnesSplat(n2, false);
			if ((n1.IsUndef || isZero1 || isAllOnes1 || (dag.ComputeNumSignBits(n1) > numPackedBits)) &&
				(n2.IsUndef || isZero2 || isAllOnes2 || (dag.ComputeNumSignBits(n2) > numPackedBits)))
			{
				v1 = n1;
				v2 = n2;
				srcVT = packVT;
				packOpcode = X86ISD.PACKSS;
				return true;
			}
			return false;
		}
		// Attempt to match against wider and wider compaction patterns.
		for (int numStages = 1; numStages <= maxStages; numStages++)
		{
			let packSVT = MVT.Integer(bitSize << numStages);
			let packVT = MVT.Vector(packSVT, numElts >> numStages);
			// Try binary shuffle.
			let binaryMask = scope List<int32>();
			CreatePackShuffleMask(type, binaryMask, false, numStages);
			if (IsTargetShuffleEquivalent(type, targetMask, binaryMask, dag, v1, v2))
			{
				if (MatchPACK(v1, v2, packVT))
					return true;
			}
			// Try unary shuffle.
			let unaryMask = scope List<int32>();
			CreatePackShuffleMask(type, unaryMask, true, numStages);
			if (IsTargetShuffleEquivalent(type, targetMask, unaryMask, dag, v1))
			{
				if (MatchPACK(v1, v1, packVT))
					return true;
			}
		}
		return false;
	}

	static SDValue LowerShuffleWithPACK(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, X86Subtarget subtarget, SelectionDAG dag)
	{
		var v1;
		var v2;
		MVT packVT = default;
		int32 packOpcode = 0;
		int sizeBits = type.Bits;
		int eltBits = type.ScalarBits;
		let maxStages = MathExtras.Log2((uint32)(64 / eltBits));
		if (!MatchShuffleWithPACK(type, ref packVT, ref v1, ref v2, ref packOpcode, mask, dag, subtarget, maxStages))
			return default;
		int currentEltBits = packVT.ScalarBits;
		let numStages = MathExtras.Log2((uint32)(currentEltBits / eltBits));
		// Don't lower multi-stage packs on AVX512, truncation is better.
		if ((numStages != 1) && (sizeBits == 128) && subtarget.HasVLX)
			return default;
		// Pack to the largest type possible:
		// vXi64/vXi32 -> PACK*SDW and vXi16 -> PACK*SWB.
		int maxPackBits = 16;
		if ((currentEltBits > 16) && ((packOpcode == X86ISD.PACKSS) || subtarget.HasSSE41))
			maxPackBits = 32;
		// Repeatedly pack down to the target size.
		SDValue res = default;
		for (int i = 0; i != numStages; i++)
		{
			let srcEltBits = Math.Min(maxPackBits, currentEltBits);
			int numSrcElts = sizeBits / srcEltBits;
			let srcSVT = MVT.Integer(srcEltBits);
			let dstSVT = MVT.Integer(srcEltBits / 2);
			let srcVT = MVT.Vector(srcSVT, numSrcElts);
			let dstVT = MVT.Vector(dstSVT, numSrcElts * 2);
			res = dag.GetNode(packOpcode, loc, dstVT, dag.GetBitcast(srcVT, v1), dag.GetBitcast(srcVT, v2));
			v1 = v2 = res;
			currentEltBits /= 2;
		}
		return res;
	}

	/// Try to emit a bitmask instruction for a shuffle.
	/// This handles cases where we can model a blend exactly as a bitmask due to
	/// one of the inputs being zeroable.
	static SDValue LowerShuffleAsBitMask(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, APInt zeroable, X86Subtarget subtarget, SelectionDAG dag)
	{
		var maskVT = type;
		var eltVT = type.Scalar;
		SDValue zero = default;
		SDValue allOnes = default;
		// Use f64 if i64 isn't legal.
		if ((eltVT == MVT.i64) && !subtarget.Is64Bit)
		{
			eltVT = MVT.f64;
			maskVT = MVT.Vector(eltVT, mask.Count);
		}
		var logicVT = type;
		if (eltVT.IsFloatingPoint)
		{
			zero = dag.GetConstantFP(0.0, loc, eltVT);
			let allOnesValue = APFloat(EVT(eltVT).FloatKind, APInt.AllOnes(eltVT.Bits));
			allOnes = dag.GetConstantFP(allOnesValue, loc, eltVT);
			logicVT = MVT.Vector(eltVT.ChangeTypeToInteger(), mask.Count);
		}
		else
		{
			zero = dag.GetConstant(0, loc, eltVT);
			allOnes = dag.GetAllOnesConstant(loc, eltVT);
		}
		let vMaskOps = scope List<SDValue>()..Resize(mask.Count, zero);
		SDValue v = default;
		let size = mask.Count;
		for (int i = 0; i < size; i++)
		{
			if (zeroable[i])
				continue;
			if ((mask[i] % size) != i)
				return default;
			// Not a blend.
			if (!v.IsValid)
				v = (mask[i] < size) ? v1 : v2;
			else if (v != ((mask[i] < size) ? v1 : v2))
				return default;
			// Can only let one input through the mask.
			vMaskOps[i] = allOnes;
		}
		if (!v.IsValid)
			return default;
		// No non-zeroable elements!
		var vMask = dag.GetBuildVector(maskVT, loc, vMaskOps);
		vMask = dag.GetBitcast(logicVT, vMask);
		v = dag.GetBitcast(logicVT, v);
		let and = dag.GetNode(ISD.AND, loc, logicVT, v, vMask);
		return dag.GetBitcast(type, and);
	}

	/// Try to emit a blend instruction for a shuffle using bit math.
	/// This is used as a fallback approach when first class blend instructions are
	/// unavailable. Currently it is only suitable for integer vectors, but could
	/// be generalized for floating point vectors if desirable.
	static SDValue LowerShuffleAsBitBlend(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, SelectionDAG dag)
	{
		let eltVT = type.Scalar;
		let zero = dag.GetConstant(0, loc, eltVT);
		let allOnes = dag.GetAllOnesConstant(loc, eltVT);
		let maskOps = scope List<SDValue>();
		let size = mask.Count;
		for (int i = 0; i < size; i++)
		{
			if ((mask[i] >= 0) && (mask[i] != i) && (mask[i] != (i + size)))
				return default;
			// Shuffled input!
			maskOps.Add((mask[i] < size) ? allOnes : zero);
		}
		let v1Mask = dag.GetBuildVector(type, loc, maskOps);
		return GetBitSelect(loc, type, v1, v2, v1Mask, dag);
	}

	static bool MatchShuffleAsBlend(MVT type, SDValue v1, SDValue v2, Span<int32> mask, APInt zeroable, ref bool forceV1Zero, ref bool forceV2Zero,
		ref uint64 blendMask)
	{
		let v1IsZeroOrUndef = v1.IsUndef || SDPattern.IsBuildVectorAllZeros(v1.mNode);
		let v2IsZeroOrUndef = v2.IsUndef || SDPattern.IsBuildVectorAllZeros(v2.mNode);
		blendMask = 0;
		forceV1Zero = false;
		forceV2Zero = false;
		let numElts = mask.Count;
		int numLanes = type.Bits / 128;
		int numEltsPerLane = numElts / numLanes;
		// For 32/64-bit elements, if we only reference one input (plus any undefs),
		// then ensure the blend mask part for that lane just references that input.
		let forceWholeLaneMasks = type.Is256BitVector && (type.ScalarBits >= 32);
		// Attempt to generate the binary blend mask. If an input is zero then
		// we can use any lane.
		for (int lane = 0; lane != numLanes; lane++)
		{
			// Keep track of the inputs used per lane.
			var laneV1InUse = false;
			var laneV2InUse = false;
			uint64 laneBlendMask = 0;
			for (int laneElt = 0; laneElt != numEltsPerLane; laneElt++)
			{
				int elt = (lane * numEltsPerLane) + laneElt;
				let m = mask[elt];
				if (m == cSentinelUndef)
					continue;
				if ((m == elt) || ((0 <= m) && (m < numElts) && IsElementEquivalent(numElts, v1, v1, m, elt)))
				{
					mask[elt] = (.)elt;
					laneV1InUse = true;
					continue;
				}
				if ((m == (elt + numElts)) || ((numElts <= m) && IsElementEquivalent(numElts, v2, v2, m - numElts, elt)))
				{
					laneBlendMask |= ((uint64)1) << laneElt;
					mask[elt] = (.)(elt + numElts);
					laneV2InUse = true;
					continue;
				}
				if (zeroable[elt])
				{
					if (v1IsZeroOrUndef)
					{
						forceV1Zero = true;
						mask[elt] = (.)elt;
						laneV1InUse = true;
						continue;
					}
					if (v2IsZeroOrUndef)
					{
						forceV2Zero = true;
						laneBlendMask |= ((uint64)1) << laneElt;
						mask[elt] = (.)(elt + numElts);
						laneV2InUse = true;
						continue;
					}
				}
				return false;
			}
			// If we only used V2 then splat the lane blend mask to avoid any demanded
			// elts from V1 in this lane (the V1 equivalent is implicit with a zero
			// blend mask bit).
			if (forceWholeLaneMasks && laneV2InUse && !laneV1InUse)
				laneBlendMask = (((uint64)1) << numEltsPerLane) - 1;
			blendMask |= laneBlendMask << (lane * numEltsPerLane);
		}
		return true;
	}

	/// Try to emit a blend instruction for a shuffle.
	/// This doesn't do any checks for the availability of instructions for blending
	/// these values. It relies on the availability of the X86ISD::BLENDI pattern to
	/// be matched in the backend with the type given. What it does check for is
	/// that the shuffle mask is a blend, or convertible into a blend with zero.
	static SDValue LowerShuffleAsBlend(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> original, APInt zeroable, X86Subtarget subtarget,
		SelectionDAG dag)
	{
		var v1;
		var v2;
		uint64 blendMask = 0;
		var forceV1Zero = false;
		var forceV2Zero = false;
		let mask = scope List<int32>(original);
		if (!MatchShuffleAsBlend(type, v1, v2, mask, zeroable, ref forceV1Zero, ref forceV2Zero, ref blendMask))
			return default;
		// Create a REAL zero vector - ISD::isBuildVectorAllZeros allows UNDEFs.
		if (forceV1Zero)
			v1 = GetZeroVector(type, subtarget, dag, loc);
		if (forceV2Zero)
			v2 = GetZeroVector(type, subtarget, dag, loc);
		let numElts = type.Count;
		switch (type)
		{
		case MVT.v4i64, MVT.v8i32:
			fallthrough;
		case MVT.v4f64, MVT.v8f32:
			fallthrough;
		case MVT.v2f64, MVT.v2i64, MVT.v4f32, MVT.v4i32, MVT.v8i16:
			return dag.GetNode(X86ISD.BLENDI, loc, type, v1, v2, dag.GetTargetConstant(blendMask, loc, MVT.i8));
		case MVT.v16i16:
			let repeatedMask = scope List<int32>();
			if (Is128BitLaneRepeatedShuffleMask(MVT.v16i16, mask, repeatedMask))
			{
				// We can lower these with PBLENDW which is mirrored across 128-bit lanes.
				blendMask = 0;
				for (int i = 0; i < 8; i++)
				{
					if (repeatedMask[i] >= 8)
						blendMask |= ((uint64)1) << i;
				}
				return dag.GetNode(X86ISD.BLENDI, loc, MVT.v16i16, v1, v2, dag.GetTargetConstant(blendMask, loc, MVT.i8));
			}
			// Use PBLENDW for lower/upper lanes and then blend lanes.
			// TODO - we should allow 2 PBLENDW here and leave shuffle combine to
			// merge to VSELECT where useful.
			uint64 loMask = blendMask & 0xFF;
			uint64 hiMask = (blendMask >> 8) & 0xFF;
			if ((loMask == 0) || (loMask == 255) || (hiMask == 0) || (hiMask == 255))
			{
				let lo = dag.GetNode(X86ISD.BLENDI, loc, MVT.v16i16, v1, v2, dag.GetTargetConstant(loMask, loc, MVT.i8));
				let hi = dag.GetNode(X86ISD.BLENDI, loc, MVT.v16i16, v1, v2, dag.GetTargetConstant(hiMask, loc, MVT.i8));
				return dag.GetVectorShuffle(MVT.v16i16, loc, lo, hi, int32[?](0, 1, 2, 3, 4, 5, 6, 7, 24, 25, 26, 27, 28, 29, 30, 31));
			}
			fallthrough;
		case MVT.v32i8:
			fallthrough;
		case MVT.v16i8:
			// Attempt to lower to a bitmask if we can. VPAND is faster than VPBLENDVB.
			let masked = LowerShuffleAsBitMask(loc, type, v1, v2, mask, zeroable, subtarget, dag);
			if (masked.IsValid)
				return masked;
			if (subtarget.HasBWI && subtarget.HasVLX)
			{
				let integerType = MVT.Integer(Math.Max(numElts, 8));
				let maskNode = dag.GetConstant(blendMask, loc, integerType);
				return GetVectorMaskingNode(v2, maskNode, v1, subtarget, dag);
			}
			// If we have VPTERNLOG, we can use that as a bit blend.
			if (subtarget.HasVLX)
			{
				let bitBlend = LowerShuffleAsBitBlend(loc, type, v1, v2, mask, dag);
				if (bitBlend.IsValid)
					return bitBlend;
			}
			// Scale the blend by the number of bytes per element.
			int scale = type.ScalarBits / 8;
			// This form of blend is always done on bytes. Compute the byte vector
			// type.
			let blendVT = MVT.Vector(MVT.i8, type.Bits / 8);
			// x86 allows load folding with blendvb from the 2nd source operand. But
			// we are still using LLVM select here (see comment below), so that's V1.
			// If V2 can be load-folded and V1 cannot be load-folded, then commute to
			// allow that load-folding possibility.
			if (!SDPattern.IsNormalLoad(v1.mNode) && SDPattern.IsNormalLoad(v2.mNode))
			{
				ShuffleVectorSDNode.CommuteMask(mask);
				Swap!(v1, v2);
			}
			// Compute the VSELECT mask. Note that VSELECT is really confusing in the
			// mix of LLVM's code generator and the x86 backend. We tell the code
			// generator that boolean values in the elements of an x86 vector register
			// are -1 for true and 0 for false. We then use the LLVM semantics of 'true'
			// mapping a select to operand #1, and 'false' mapping to operand #2. The
			// reality in x86 is that vector masks (pre-AVX-512) use only the high bit
			// of the element (the remaining are ignored) and 0 in that high bit would
			// mean operand #1 while 1 in the high bit would mean operand #2. So while
			// the LLVM model for boolean values in vector elements gets the relevant
			// bit set, it is set backwards and over constrained relative to x86's
			// actual model.
			let vselectMask = scope List<SDValue>();
			let size = mask.Count;
			for (int i = 0; i < size; i++)
			{
				for (int j = 0; j < scale; j++)
					vselectMask.Add((mask[i] < 0) ? dag.GetUndef(MVT.i8) : dag.GetSignedConstant((mask[i] < size) ? -1 : 0, loc, MVT.i8));
			}
			v1 = dag.GetBitcast(blendVT, v1);
			v2 = dag.GetBitcast(blendVT, v2);
			return dag.GetBitcast(type, dag.GetSelect(loc, blendVT, dag.GetBuildVector(blendVT, loc, vselectMask), v1, v2));
		case MVT.v16f32, MVT.v8f64, MVT.v8i64, MVT.v16i32, MVT.v32i16, MVT.v64i8:
			// Attempt to lower to a bitmask if we can. Only if not optimizing for size.
			let optForSize = dag.ShouldOptForSize;
			if (!optForSize)
			{
				let masked = LowerShuffleAsBitMask(loc, type, v1, v2, mask, zeroable, subtarget, dag);
				if (masked.IsValid)
					return masked;
			}
			// Otherwise load an immediate into a GPR, cast to k-register, and use a
			// masked move.
			let integerType = MVT.Integer(Math.Max(numElts, 8));
			let maskNode = dag.GetConstant(blendMask, loc, integerType);
			return GetVectorMaskingNode(v2, maskNode, v1, subtarget, dag);
		default:
			Runtime.FatalError("Not a supported integer vector type!");
		}
	}

	/// Try to lower as a blend of elements from two inputs followed by
	/// a single-input permutation.
	/// This matches the pattern where we can blend elements from two inputs and
	/// then reduce the shuffle to a single-input permutation.
	static SDValue LowerShuffleAsBlendAndPermute(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, SelectionDAG dag, bool immBlends = false)
	{
		// We build up the blend mask while checking whether a blend is a viable way
		// to reduce the shuffle.
		let blendMask = scope List<int32>()..Resize(mask.Count, -1);
		let permuteMask = scope List<int32>()..Resize(mask.Count, -1);
		let size = mask.Count;
		for (int i = 0; i < size; i++)
		{
			if (mask[i] < 0)
				continue;
			if (blendMask[(mask[i] % size)] < 0)
				blendMask[(mask[i] % size)] = mask[i];
			else if (blendMask[(mask[i] % size)] != mask[i])
				return default;
			// Can't blend in the needed input!
			permuteMask[i] = (.)(mask[i] % size);
		}
		// If only immediate blends, then bail if the blend mask can't be widened to
		// i16.
		int eltSize = type.ScalarBits;
		if (immBlends && (eltSize == 8) && !CanWidenShuffleElements(blendMask))
			return default;
		let v = dag.GetVectorShuffle(type, loc, v1, v2, blendMask);
		return dag.GetVectorShuffle(type, loc, v, dag.GetUndef(type), permuteMask);
	}

	/// Try to lower as an unpack of elements from two inputs followed by
	/// a single-input permutation.
	/// This matches the pattern where we can unpack elements from two inputs and
	/// then reduce the shuffle to a single-input (wider) permutation.
	static SDValue LowerShuffleAsUNPCKAndPermute(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, SelectionDAG dag)
	{
		let numElts = mask.Count;
		int numLanes = type.Bits / 128;
		int numLaneElts = numElts / numLanes;
		int numHalfLaneElts = numLaneElts / 2;
		var matchLo = true;
		var matchHi = true;
		SDValue[?] ops = .(dag.GetUndef(type), dag.GetUndef(type));
		// Determine UNPCKL/UNPCKH type and operand order.
		for (int elt = 0; elt != numElts; elt++)
		{
			let m = mask[elt];
			if (m < 0)
				continue;
			// Normalize the mask value depending on whether it's V1 or V2.
			var normM = m;
			var op = ref ops[elt & 1];
			if ((m < numElts) && (op.IsUndef || (op == v1)))
				op = v1;
			else if ((numElts <= m) && (op.IsUndef || (op == v2)))
			{
				op = v2;
				normM -= (.)numElts;
			}
			else
				return default;
			var matchLoAnyLane = false;
			var matchHiAnyLane = false;
			for (int lane = 0; lane != numElts; lane += numLaneElts)
			{
				let lo = lane;
				int mid = lane + numHalfLaneElts;
				int hi = lane + numLaneElts;
				matchLoAnyLane |= IsUndefOrInRange(normM, lo, mid);
				matchHiAnyLane |= IsUndefOrInRange(normM, mid, hi);
				if (matchLoAnyLane || matchHiAnyLane)
					break;
			}
			matchLo &= matchLoAnyLane;
			matchHi &= matchHiAnyLane;
			if (!matchLo && !matchHi)
				return default;
		}
		// Element indices have changed after unpacking. Calculate permute mask
		// so that they will be put back to the position as dictated by the
		// original shuffle mask indices.
		let permuteMask = scope List<int32>()..Resize(numElts, -1);
		for (int elt = 0; elt != numElts; elt++)
		{
			let m = mask[elt];
			if (m < 0)
				continue;
			var normM = m;
			if (numElts <= m)
				normM -= (.)numElts;
			let isFirstOp = m < numElts;
			int baseMaskElt = (numLaneElts * (normM / numLaneElts)) + (2 * (normM % numHalfLaneElts));
			if ((isFirstOp && (v1 == ops[0])) || (!isFirstOp && (v2 == ops[0])))
				permuteMask[elt] = (.)baseMaskElt;
			else if ((isFirstOp && (v1 == ops[1])) || (!isFirstOp && (v2 == ops[1])))
				permuteMask[elt] = (.)(baseMaskElt + 1);
		}
		int unpckOp = matchLo ? X86ISD.UNPCKL : X86ISD.UNPCKH;
		let unpck = dag.GetNode((.)unpckOp, loc, type, ops);
		return dag.GetVectorShuffle(type, loc, unpck, dag.GetUndef(type), permuteMask);
	}

	/// Try to lower a shuffle as a permute of the inputs followed by an
	/// UNPCK instruction.
	/// This specifically targets cases where we end up with alternating between
	/// the two inputs, and so can permute them into something that feeds a single
	/// UNPCK instruction. Note that this routine only targets integer vectors
	/// because for floating point vectors we have a generalized SHUFPS lowering
	/// strategy that handles everything that doesn't *exactly* match an unpack,
	/// making this clever lowering unnecessary.
	static SDValue LowerShuffleAsPermuteAndUnpack(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, X86Subtarget subtarget, SelectionDAG dag)
	{
		var v1;
		var v2;
		let size = mask.Count;
		// This routine only supports 128-bit integer dual input vectors.
		if (type.IsFloatingPoint || !type.Is128BitVector || v2.IsUndef)
			return default;
		int numLoInputs = CountIf(mask, scope (m) => (m >= 0) && ((m % size) < (size / 2)));
		int numHiInputs = CountIf(mask, scope (m) => (m % size) >= (size / 2));
		let unpackLo = numLoInputs >= numHiInputs;
		SDValue TryUnpack(int scalarSize, int scale)
		{
			let v1Mask = scope List<int32>()..Resize(size, -1);
			let v2Mask = scope List<int32>()..Resize(size, -1);
			for (int i = 0; i < size; i++)
			{
				if (mask[i] < 0)
					continue;
				// Each element of the unpack contains Scale elements from this mask.
				int unpackIdx = i / scale;
				// We only handle the case where V1 feeds the first slots of the unpack.
				// We rely on canonicalization to ensure this is the case.
				if (((unpackIdx % 2) == 0) != (mask[i] < size))
					return default;
				// Setup the mask for this input. The indexing is tricky as we have to
				// handle the unpack stride.
				let vMask = ((unpackIdx % 2) == 0) ? v1Mask : v2Mask;
				vMask[(((unpackIdx / 2) * scale) + (i % scale)) + (unpackLo ? 0 : (size / 2))] = (.)(mask[i] % size);
			}
			// If we will have to shuffle both inputs to use the unpack, check whether
			// we can just unpack first and shuffle the result. If so, skip this unpack.
			if (((numLoInputs == 0) || (numHiInputs == 0)) && !IsNoopShuffleMask(v1Mask) && !IsNoopShuffleMask(v2Mask))
				return default;
			// Shuffle the inputs into place.
			v1 = dag.GetVectorShuffle(type, loc, v1, dag.GetUndef(type), v1Mask);
			v2 = dag.GetVectorShuffle(type, loc, v2, dag.GetUndef(type), v2Mask);
			// Cast the inputs to the type we will use to unpack them.
			let unpackVT = MVT.Vector(MVT.Integer(scalarSize), size / scale);
			v1 = dag.GetBitcast(unpackVT, v1);
			v2 = dag.GetBitcast(unpackVT, v2);
			// Unpack the inputs and cast the result back to the desired type.
			return dag.GetBitcast(type, dag.GetNode(unpackLo ? X86ISD.UNPCKL : X86ISD.UNPCKH, loc, unpackVT, v1, v2));
		}
		// We try each unpack from the largest to the smallest to try and find one
		// that fits this mask.
		int origScalarSize = type.ScalarBits;
		for (int scalarSize = 64; scalarSize >= origScalarSize; scalarSize /= 2)
		{
			let unpack = TryUnpack(scalarSize, scalarSize / origScalarSize);
			if (unpack.IsValid)
				return unpack;
		}
		// If we're shuffling with a zero vector then we're better off not doing
		// VECTOR_SHUFFLE(UNPCK()) as we lose track of those zero elements.
		if (SDPattern.IsBuildVectorAllZeros(v1.mNode) || SDPattern.IsBuildVectorAllZeros(v2.mNode))
			return default;
		// If none of the unpack-rooted lowerings worked (or were profitable) try an
		// initial unpack.
		if ((numLoInputs == 0) || (numHiInputs == 0))
		{
			int halfOffset = (numLoInputs == 0) ? (size / 2) : 0;
			// FIXME: We could consider the total complexity of the permute of each
			// possible unpacking. Or at the least we should consider how many
			// half-crossings are created.
			// FIXME: We could consider commuting the unpacks.
			let permMask = scope List<int32>()..Resize(size, -1);
			for (int i = 0; i < size; i++)
			{
				if (mask[i] < 0)
					continue;
				permMask[i] = (.)((2 * ((mask[i] % size) - halfOffset)) + ((mask[i] < size) ? 0 : 1));
			}
			return dag.GetVectorShuffle(type, loc, dag.GetNode((numLoInputs == 0) ?
				X86ISD.UNPCKH : X86ISD.UNPCKL, loc, type, v1, v2), dag.GetUndef(type), permMask);
		}
		return default;
	}

	/// Helper to form a PALIGNR-based rotate+permute, merging 2 inputs and then
	/// permuting the elements of the result in place.
	static SDValue LowerShuffleAsByteRotateAndPermute(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, X86Subtarget subtarget, SelectionDAG dag)
	{
		if ((type.Is128BitVector && !subtarget.HasSSSE3) || (type.Is256BitVector && !subtarget.HasAVX2) || (type.Is512BitVector && !subtarget.HasBWI))
			return default;
		// We don't currently support lane crossing permutes.
		if (Is128BitLaneCrossingShuffleMask(type, mask))
			return default;
		int scale = type.ScalarBits / 8;
		int numLanes = type.Bits / 128;
		let numElts = type.Count;
		int numEltsPerLane = numElts / numLanes;
		// Determine range of mask elts.
		var blend1 = true;
		var blend2 = true;
		var range1 = (2147483647, -2147483647 - 1);
		var range2 = (2147483647, -2147483647 - 1);
		for (int lane = 0; lane != numElts; lane += numEltsPerLane)
		{
			for (int elt = 0; elt != numEltsPerLane; elt++)
			{
				var m = mask[lane + elt];
				if (m < 0)
					continue;
				if (m < numElts)
				{
					blend1 &= m == (lane + elt);
					m = (.)(m % numEltsPerLane);
					range1.0 = Math.Min(range1.0, m);
					range1.1 = Math.Max(range1.1, m);
				}
				else
				{
					m -= (.)numElts;
					blend2 &= m == (lane + elt);
					m = (.)(m % numEltsPerLane);
					range2.0 = Math.Min(range2.0, m);
					range2.1 = Math.Max(range2.1, m);
				}
			}
		}
		// Bail if we don't need both elements.
		// TODO - it might be worth doing this for unary shuffles if the permute
		// can be widened.
		if (!((0 <= range1.0) && (range1.1 < numEltsPerLane)) || !((0 <= range2.0) && (range2.1 < numEltsPerLane)))
			return default;
		if ((type.Bits > 128) && (blend1 || blend2))
			return default;
		// Rotate the 2 ops so we can access both ranges, then permute the result.
		SDValue RotateAndPermute(SDValue lo, SDValue hi, int rotAmt, int ofs)
		{
			let byteVT = MVT.Vector(MVT.i8, type.Bits / 8);
			let rotate = dag.GetBitcast(type, dag.GetNode(X86ISD.PALIGNR, loc, byteVT, dag.GetBitcast(byteVT, hi), dag.GetBitcast(byteVT, lo),
				dag.GetTargetConstant((uint64)(scale * rotAmt), loc, MVT.i8)));
			let permMask = scope List<int32>()..Resize(numElts, cSentinelUndef);
			for (int lane = 0; lane != numElts; lane += numEltsPerLane)
			{
				for (int elt = 0; elt != numEltsPerLane; elt++)
				{
					let m = mask[lane + elt];
					if (m < 0)
						continue;
					if (m < numElts)
						permMask[lane + elt] = (.)(lane + (((m + ofs) - rotAmt) % numEltsPerLane));
					else
						permMask[lane + elt] = (.)(lane + (((m - ofs) - rotAmt) % numEltsPerLane));
				}
			}
			return dag.GetVectorShuffle(type, loc, rotate, dag.GetUndef(type), permMask);
		}
		// Check if the ranges are small enough to rotate from either direction.
		if (range2.1 < range1.0)
			return RotateAndPermute(v1, v2, range1.0, 0);
		if (range1.1 < range2.0)
			return RotateAndPermute(v2, v1, range2.0, numElts);
		return default;
	}

	static bool IsBroadcastShuffleMask(Span<int32> mask) => IsUndefOrEqual(mask, 0);

	static bool IsNoopOrBroadcastShuffleMask(Span<int32> mask) => IsNoopShuffleMask(mask) || IsBroadcastShuffleMask(mask);

	/// Check if the Mask consists of the same element repeated multiple times.
	static bool IsSingleElementRepeatedMask(Span<int32> mask)
	{
		int numUndefs = 0;
		int? uniqueElt = null;
		for (let elt in mask)
		{
			if (elt == cSentinelUndef)
			{
				numUndefs++;
				continue;
			}
			if (uniqueElt.HasValue && (uniqueElt.Value != elt))
				return false;
			uniqueElt = elt;
		}
		// Make sure the element is repeated enough times by checking the number of
		// undefs is small.
		return (numUndefs <= (mask.Count / 2)) && uniqueElt.HasValue;
	}

	/// Generic routine to decompose a shuffle and blend into independent
	/// blends and permutes.
	/// This matches the extremely common pattern for handling combined
	/// shuffle+blend operations on newer X86 ISAs where we have very fast blend
	/// operations. It will try to pick the best arrangement of shuffles and
	/// blends. For vXi8/vXi16 shuffles we may use unpack instead of blend.
	static SDValue LowerShuffleAsDecomposedShuffleMerge(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, APInt zeroable, X86Subtarget subtarget,
		SelectionDAG dag)
	{
		var v1;
		var v2;
		let numElts = mask.Count;
		int numLanes = type.Bits / 128;
		int numEltsPerLane = numElts / numLanes;
		// Shuffle the input elements into the desired positions in V1 and V2 and
		// unpack/blend them together.
		var isAlternating = true;
		var v1Zero = true;
		var v2Zero = true;
		let v1Mask = scope List<int32>()..Resize(numElts, -1);
		let v2Mask = scope List<int32>()..Resize(numElts, -1);
		let finalMask = scope List<int32>()..Resize(numElts, -1);
		for (int i = 0; i < numElts; i++)
		{
			let m = mask[i];
			if ((m >= 0) && (m < numElts))
			{
				v1Mask[i] = m;
				finalMask[i] = (.)i;
				v1Zero &= zeroable[i];
				isAlternating &= (i & 1) == 0;
			}
			else if (m >= numElts)
			{
				v2Mask[i] = (.)(m - numElts);
				finalMask[i] = (.)(i + numElts);
				v2Zero &= zeroable[i];
				isAlternating &= (i & 1) == 1;
			}
		}
		// If we effectively only demand the 0'th element of \p Input, and not only
		// as 0'th element, then broadcast said input,
		// and change \p InputMask to be a no-op (identity) mask.
		void CanonicalizeBroadcastableInput(ref SDValue input, Span<int32> inputMask)
		{
			var inputMask;
			int eltSizeInBits = input.ScalarBits;
			if (!subtarget.HasAVX2 && (!subtarget.HasAVX || (eltSizeInBits < 32) || !X86ISelHelpers.MayFoldLoad(input, subtarget)))
				return;
			if (IsNoopShuffleMask(inputMask))
				return;
			input = dag.GetNode(X86ISD.VBROADCAST, loc, type, input);
			for (int i < inputMask.Length)
			{
				if (inputMask[i] >= 0)
					inputMask[i] = (.)i;
			}
		}
		// Currently, we may need to produce one shuffle per input, and blend results.
		// It is possible that the shuffle for one of the inputs is already a no-op.
		// See if we can simplify non-no-op shuffles into broadcasts,
		// which we consider to be strictly better than an arbitrary shuffle.
		if (IsNoopOrBroadcastShuffleMask(v1Mask) && IsNoopOrBroadcastShuffleMask(v2Mask))
		{
			CanonicalizeBroadcastableInput(ref v1, v1Mask);
			CanonicalizeBroadcastableInput(ref v2, v2Mask);
		}
		// Try to lower with the simpler initial blend/unpack/rotate strategies unless
		// one of the input shuffles would be a no-op. We prefer to shuffle inputs as
		// the shuffle may be able to fold with a load or other benefit. However, when
		// we'll have to do 2x as many shuffles in order to achieve this, a 2-input
		// pre-shuffle first is a better strategy.
		if (!IsNoopShuffleMask(v1Mask) && !IsNoopShuffleMask(v2Mask))
		{
			// If we don't have blends, see if we can create a cheap unpack.
			if (!subtarget.HasSSE41 && type.Is128BitVector && (Is128BitUnpackShuffleMask(v1Mask, dag) || Is128BitUnpackShuffleMask(v2Mask, dag)))
			{
				let permUnpack = LowerShuffleAsPermuteAndUnpack(loc, type, v1, v2, mask, subtarget, dag);
				if (permUnpack.IsValid)
					return permUnpack;
			}
			// Only prefer immediate blends to unpack/rotate.
			let blendPerm = LowerShuffleAsBlendAndPermute(loc, type, v1, v2, mask, dag, true);
			if (blendPerm.IsValid)
				return blendPerm;
			// If either input vector provides only a single element which is repeated
			// multiple times, unpacking from both input vectors would generate worse
			// code. e.g. for
			// t5: v16i8 = vector_shuffle<16,0,16,1,16,2,16,3,16,4,16,5,16,6,16,7> t2, t4
			// it is better to process t4 first to create a vector of t4[0], then unpack
			// that vector with t2.
			if (!v1Zero && !v2Zero && !IsSingleElementRepeatedMask(v1Mask) && !IsSingleElementRepeatedMask(v2Mask))
			{
				let unpackPerm = LowerShuffleAsUNPCKAndPermute(loc, type, v1, v2, mask, dag);
				if (unpackPerm.IsValid)
					return unpackPerm;
			}
			let rotatePerm = LowerShuffleAsByteRotateAndPermute(loc, type, v1, v2, mask, subtarget, dag);
			if (rotatePerm.IsValid)
				return rotatePerm;
			// Unpack/rotate failed - try again with variable blends.
			let blendPerm = LowerShuffleAsBlendAndPermute(loc, type, v1, v2, mask, dag);
			if (blendPerm.IsValid)
				return blendPerm;
			if (type.ScalarBits >= 32)
			{
				let permUnpack = LowerShuffleAsPermuteAndUnpack(loc, type, v1, v2, mask, subtarget, dag);
				if (permUnpack.IsValid)
					return permUnpack;
			}
		}
		// If the final mask is an alternating blend of vXi8/vXi16, convert to an
		// UNPCKL(SHUFFLE, SHUFFLE) pattern.
		// TODO: It doesn't have to be alternating - but each lane mustn't have more
		// than half the elements coming from each source.
		if (isAlternating && (type.ScalarBits < 32))
		{
			AssignRepeated<int32>(v1Mask, numElts, -1);
			AssignRepeated<int32>(v2Mask, numElts, -1);
			AssignRepeated<int32>(finalMask, numElts, -1);
			for (int i = 0; i != numElts; i += numEltsPerLane)
			{
				for (int j = 0; j != numEltsPerLane; j++)
				{
					let m = mask[i + j];
					if ((m >= 0) && (m < numElts))
					{
						v1Mask[i + (j / 2)] = m;
						finalMask[i + j] = (.)(i + (j / 2));
					}
					else if (m >= numElts)
					{
						v2Mask[i + (j / 2)] = (.)(m - numElts);
						finalMask[i + j] = (.)((i + (j / 2)) + numElts);
					}
				}
			}
		}
		v1 = dag.GetVectorShuffle(type, loc, v1, dag.GetUndef(type), v1Mask);
		v2 = dag.GetVectorShuffle(type, loc, v2, dag.GetUndef(type), v2Mask);
		return dag.GetVectorShuffle(type, loc, v1, v2, finalMask);
	}

	/// The left bit rotation in elements that repeats in each sub group, or -1.
	static int MatchBitRotationOfSubGroups(Span<int32> mask, int numSubElts)
	{
		int rotateAmt = -1;
		for (int i = 0; i != mask.Length; i += numSubElts)
		{
			for (int j < numSubElts)
			{
				let m = mask[i + j];
				if (m < 0)
					continue;
				if ((m < i) || (m >= (i + numSubElts)))
					return -1;
				let offset = (numSubElts - (m - (i + j))) % numSubElts;
				if ((0 <= rotateAmt) && (offset != rotateAmt))
					return -1;
				rotateAmt = offset;
			}
		}
		return rotateAmt;
	}

	/// ShuffleVectorInst::isBitRotateMask of llvm/lib/IR/Instructions.cpp.
	static bool IsBitRotateMask(Span<int32> mask, int eltSizeInBits, int minSubElts, int maxSubElts, ref int numSubElts, ref int rotateAmt)
	{
		for (numSubElts = minSubElts; numSubElts <= maxSubElts; numSubElts *= 2)
		{
			let eltRotateAmt = MatchBitRotationOfSubGroups(mask, numSubElts);
			if (eltRotateAmt < 0)
				continue;
			rotateAmt = eltRotateAmt * eltSizeInBits;
			return true;
		}
		return false;
	}

	static int MatchShuffleAsBitRotate(ref MVT rotateVT, int eltSizeInBits, X86Subtarget subtarget, Span<int32> mask)
	{
		// AVX512 only has vXi32/vXi64 rotates, so limit the rotation sub group size.
		int minSubElts = subtarget.HasAVX512 ? Math.Max(32 / eltSizeInBits, 2) : 2;
		int maxSubElts = 64 / eltSizeInBits;
		int rotateAmt = 0;
		int numSubElts = 0;
		if (!IsBitRotateMask(mask, eltSizeInBits, minSubElts, maxSubElts, ref numSubElts, ref rotateAmt))
			return -1;
		let numElts = mask.Count;
		let rotateSVT = MVT.Integer(eltSizeInBits * numSubElts);
		rotateVT = MVT.Vector(rotateSVT, numElts / numSubElts);
		return rotateAmt;
	}

	/// Lower shuffle using X86ISD::VROTLI rotations.
	static SDValue LowerShuffleAsBitRotate(SDLoc loc, MVT type, SDValue v1, Span<int32> mask, X86Subtarget subtarget, SelectionDAG dag)
	{
		var v1;
		// Only XOP + AVX512 targets have bit rotation instructions.
		// If we at least have SSSE3 (PSHUFB) then we shouldn't attempt to use this.
		let isLegal = (type.Is128BitVector && subtarget.HasXOP) || subtarget.HasAVX512;
		if (!isLegal && subtarget.HasSSE3)
			return default;
		MVT rotateVT = default;
		let rotateAmt = MatchShuffleAsBitRotate(ref rotateVT, type.ScalarBits, subtarget, mask);
		if (rotateAmt < 0)
			return default;
		// For pre-SSSE3 targets, if we are shuffling vXi8 elts then ISD::ROTL,
		// expanded to OR(SRL,SHL), will be more efficient, but if they can
		// widen to vXi16 or more then existing lowering should will be better.
		if (!isLegal)
		{
			if ((rotateAmt % 16) == 0)
				return default;
			// TODO: Use getTargetVShiftByConstNode.
			let shlAmt = rotateAmt;
			int srlAmt = rotateVT.ScalarBits - rotateAmt;
			v1 = dag.GetBitcast(rotateVT, v1);
			let shl = dag.GetNode(X86ISD.VSHLI, loc, rotateVT, v1, dag.GetTargetConstant((uint64)shlAmt, loc, MVT.i8));
			let srl = dag.GetNode(X86ISD.VSRLI, loc, rotateVT, v1, dag.GetTargetConstant((uint64)srlAmt, loc, MVT.i8));
			let rot = dag.GetNode(ISD.OR, loc, rotateVT, shl, srl);
			return dag.GetBitcast(type, rot);
		}
		let rot = dag.GetNode(X86ISD.VROTLI, loc, rotateVT, dag.GetBitcast(rotateVT, v1), dag.GetTargetConstant((uint64)rotateAmt, loc, MVT.i8));
		return dag.GetBitcast(type, rot);
	}

	/// Try to match a vector shuffle as an element rotation.
	/// This is used for support PALIGNR for SSSE3 or VALIGND/Q for AVX512.
	static int MatchShuffleAsElementRotate(ref SDValue v1, ref SDValue v2, Span<int32> mask)
	{
		let numElts = mask.Count;
		// We need to detect various ways of spelling a rotation:
		//   [11, 12, 13, 14, 15,  0,  1,  2]
		//   [-1, 12, 13, 14, -1, -1,  1, -1]
		//   [-1, -1, -1, -1, -1, -1,  1,  2]
		//   [ 3,  4,  5,  6,  7,  8,  9, 10]
		//   [-1,  4,  5,  6, -1, -1,  9, -1]
		//   [-1,  4,  5,  6, -1, -1, -1, -1]
		int rotation = 0;
		SDValue lo = default;
		SDValue hi = default;
		for (int i = 0; i < numElts; i++)
		{
			let m = mask[i];
			if (m < 0)
				continue;
			// Determine where a rotated vector would have started.
			int startIdx = i - (m % numElts);
			if (startIdx == 0)
				return -1;
			// If we found the tail of a vector the rotation must be the missing
			// front. If we found the head of a vector, it must be how much of the
			// head.
			int candidateRotation = (startIdx < 0) ? -startIdx : (numElts - startIdx);
			if (rotation == 0)
				rotation = candidateRotation;
			else if (rotation != candidateRotation)
				return -1;
			// Compute which value this mask is pointing at.
			let maskV = (m < numElts) ? v1 : v2;
			// Compute which of the two target values this index should be assigned
			// to. This reflects whether the high elements are remaining or the low
			// elements are remaining.
			var targetV = (startIdx < 0) ? hi : lo;
			// Either set up this value if we've not encountered it before, or check
			// that it remains consistent.
			if (!targetV.IsValid)
				targetV = maskV;
			else if (targetV != maskV)
				return -1;
			if (startIdx < 0)
				hi = targetV;
			else
				lo = targetV;
		}
		// Check that we successfully analyzed the mask, and normalize the results.
		if (!lo.IsValid)
			lo = hi;
		else if (!hi.IsValid)
			hi = lo;
		v1 = lo;
		v2 = hi;
		return rotation;
	}

	/// Try to lower a vector shuffle as a byte rotation.
	/// SSSE3 has a generic PALIGNR instruction in x86 that will do an arbitrary
	/// byte-rotation of the concatenation of two vectors; pre-SSSE3 can use
	/// a PSRLDQ/PSLLDQ/POR pattern to get a similar effect. This routine will
	/// try to generically lower a vector shuffle through such an pattern. It
	/// does not check for the profitability of lowering either as PALIGNR or
	/// PSRLDQ/PSLLDQ/POR, only whether the mask is valid to lower in that form.
	/// This matches shuffle vectors that look like:
	///   v8i16 [11, 12, 13, 14, 15, 0, 1, 2]
	/// Essentially it concatenates V1 and V2, shifts right by some number of
	/// elements, and takes the low elements as the result. Note that while this is
	/// specified as a *right shift* because x86 is little-endian, it is a *left
	/// rotate* of the vector lanes.
	static int MatchShuffleAsByteRotate(MVT type, ref SDValue v1, ref SDValue v2, Span<int32> mask)
	{
		// Don't accept any shuffles with zero elements.
		if (IsAnyZero(mask))
			return -1;
		// PALIGNR works on 128-bit lanes.
		let repeatedMask = scope List<int32>();
		if (!Is128BitLaneRepeatedShuffleMask(type, mask, repeatedMask))
			return -1;
		let rotation = MatchShuffleAsElementRotate(ref v1, ref v2, repeatedMask);
		if (rotation <= 0)
			return -1;
		// PALIGNR rotates bytes, so we need to scale the
		// rotation based on how many bytes are in the vector lane.
		let numElts = repeatedMask.Count;
		int scale = 16 / numElts;
		return rotation * scale;
	}

	static SDValue LowerShuffleAsByteRotate(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, X86Subtarget subtarget, SelectionDAG dag)
	{
		var lo = v1;
		var hi = v2;
		let byteRotation = MatchShuffleAsByteRotate(type, ref lo, ref hi, mask);
		if (byteRotation <= 0)
			return default;
		// Cast the inputs to i8 vector of correct length to match PALIGNR or
		// PSLLDQ/PSRLDQ.
		let byteVT = MVT.Vector(MVT.i8, type.Bits / 8);
		lo = dag.GetBitcast(byteVT, lo);
		hi = dag.GetBitcast(byteVT, hi);
		// SSSE3 targets can use the palignr instruction.
		if (subtarget.HasSSSE3)
			return dag.GetBitcast(type, dag.GetNode(X86ISD.PALIGNR, loc, byteVT, lo, hi, dag.GetTargetConstant((uint64)byteRotation, loc, MVT.i8)));
		// Default SSE2 implementation
		int loByteShift = 16 - byteRotation;
		let hiByteShift = byteRotation;
		let loShift = dag.GetNode(X86ISD.VSHLDQ, loc, MVT.v16i8, lo, dag.GetTargetConstant((uint64)loByteShift, loc, MVT.i8));
		let hiShift = dag.GetNode(X86ISD.VSRLDQ, loc, MVT.v16i8, hi, dag.GetTargetConstant((uint64)hiByteShift, loc, MVT.i8));
		return dag.GetBitcast(type, dag.GetNode(ISD.OR, loc, MVT.v16i8, loShift, hiShift));
	}

	/// Try to lower a vector shuffle as a dword/qword rotation.
	/// AVX512 has a VALIGND/VALIGNQ instructions that will do an arbitrary
	/// rotation of the concatenation of two vectors; This routine will
	/// try to generically lower a vector shuffle through such an pattern.
	/// Essentially it concatenates V1 and V2, shifts right by some number of
	/// elements, and takes the low elements as the result. Note that while this is
	/// specified as a *right shift* because x86 is little-endian, it is a *left
	/// rotate* of the vector lanes.
	static SDValue LowerShuffleAsVALIGN(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, APInt zeroable, X86Subtarget subtarget, SelectionDAG dag)
	{
		// 128/256-bit vectors are only supported with VLX.
		var lo = v1;
		var hi = v2;
		let rotation = MatchShuffleAsElementRotate(ref lo, ref hi, mask);
		if (0 < rotation)
			return dag.GetNode(X86ISD.VALIGN, loc, type, lo, hi, dag.GetTargetConstant((uint64)rotation, loc, MVT.i8));
		// See if we can use VALIGN as a cross-lane version of VSHLDQ/VSRLDQ.
		// TODO: Pull this out as a matchShuffleAsElementShift helper?
		// TODO: We can probably make this more aggressive and use shift-pairs like
		// lowerShuffleAsByteShiftMask.
		let numElts = mask.Count;
		let zeroLo = zeroable.CountTrailingOnes();
		let zeroHi = zeroable.CountLeadingOnes();
		if ((zeroLo == 0) && (zeroHi == 0))
			return default;
		if (zeroLo != 0)
		{
			let src = (mask[zeroLo] < numElts) ? v1 : v2;
			int low = (mask[zeroLo] < numElts) ? 0 : numElts;
			if (IsSequentialOrUndefInRange(mask, zeroLo, numElts - zeroLo, low))
			{
				return dag.GetNode(X86ISD.VALIGN, loc, type, src, GetZeroVector(type, subtarget, dag, loc), dag.GetTargetConstant((uint64)(numElts - zeroLo), loc,
					MVT.i8));
			}
		}
		if (zeroHi != 0)
		{
			let src = (mask[0] < numElts) ? v1 : v2;
			int low = (mask[0] < numElts) ? 0 : numElts;
			if (IsSequentialOrUndefInRange(mask, 0, numElts - zeroHi, low + zeroHi))
				return dag.GetNode(X86ISD.VALIGN, loc, type, GetZeroVector(type, subtarget, dag, loc), src, dag.GetTargetConstant((uint64)zeroHi, loc, MVT.i8));
		}
		return default;
	}

	/// Try to lower a vector shuffle as a byte shift sequence.
	static SDValue LowerShuffleAsByteShiftMask(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, APInt zeroable, X86Subtarget subtarget,
		SelectionDAG dag)
	{
		// We need a shuffle that has zeros at one/both ends and a sequential
		// shuffle from one source within.
		let zeroLo = zeroable.CountTrailingOnes();
		let zeroHi = zeroable.CountLeadingOnes();
		if ((zeroLo == 0) && (zeroHi == 0))
			return default;
		let numElts = mask.Count;
		int len = numElts - (zeroLo + zeroHi);
		if (!IsSequentialOrUndefInRange(mask, zeroLo, len, mask[zeroLo]))
			return default;
		int scale = type.ScalarBits / 8;
		let stubMask = mask.Slice(zeroLo, len);
		if (!IsUndefOrInRange(stubMask, 0, numElts) && !IsUndefOrInRange(stubMask, numElts, 2 * numElts))
			return default;
		var res = (mask[zeroLo] < numElts) ? v1 : v2;
		res = dag.GetBitcast(MVT.v16i8, res);
		// Use VSHLDQ/VSRLDQ ops to zero the ends of a vector and leave an
		// inner sequential set of elements, possibly offset:
		// 01234567 --> zzzzzz01 --> 1zzzzzzz
		// 01234567 --> 4567zzzz --> zzzzz456
		// 01234567 --> z0123456 --> 3456zzzz --> zz3456zz
		if (zeroLo == 0)
		{
			int shift = (numElts - 1) - (mask[(zeroLo + len) - 1] % numElts);
			res = dag.GetNode(X86ISD.VSHLDQ, loc, MVT.v16i8, res, dag.GetTargetConstant((uint64)(scale * shift), loc, MVT.i8));
			res = dag.GetNode(X86ISD.VSRLDQ, loc, MVT.v16i8, res, dag.GetTargetConstant((uint64)(scale * zeroHi), loc, MVT.i8));
		}
		else if (zeroHi == 0)
		{
			int shift = mask[zeroLo] % numElts;
			res = dag.GetNode(X86ISD.VSRLDQ, loc, MVT.v16i8, res, dag.GetTargetConstant((uint64)(scale * shift), loc, MVT.i8));
			res = dag.GetNode(X86ISD.VSHLDQ, loc, MVT.v16i8, res, dag.GetTargetConstant((uint64)(scale * zeroLo), loc, MVT.i8));
		}
		else if (!subtarget.HasSSSE3)
		{
			// If we don't have PSHUFB then its worth avoiding an AND constant mask
			// by performing 3 byte shifts. Shuffle combining can kick in above that.
			// TODO: There may be some cases where VSH{LR}DQ+PAND is still better.
			int shift = (numElts - 1) - (mask[(zeroLo + len) - 1] % numElts);
			res = dag.GetNode(X86ISD.VSHLDQ, loc, MVT.v16i8, res, dag.GetTargetConstant((uint64)(scale * shift), loc, MVT.i8));
			shift += mask[zeroLo] % numElts;
			res = dag.GetNode(X86ISD.VSRLDQ, loc, MVT.v16i8, res, dag.GetTargetConstant((uint64)(scale * shift), loc, MVT.i8));
			res = dag.GetNode(X86ISD.VSHLDQ, loc, MVT.v16i8, res, dag.GetTargetConstant((uint64)(scale * zeroLo), loc, MVT.i8));
		}
		else
			return default;
		return dag.GetBitcast(type, res);
	}

	/// Try to lower a vector shuffle as a bit shift (shifts in zeros).
	/// Attempts to match a shuffle mask against the PSLL(W/D/Q/DQ) and
	/// PSRL(W/D/Q/DQ) SSE2 and AVX2 logical bit-shift instructions. The function
	/// matches elements from one of the input vectors shuffled to the left or
	/// right with zeroable elements 'shifted in'. It handles both the strictly
	/// bit-wise element shifts and the byte shift across an entire 128-bit double
	/// quad word lane.
	/// PSHL : (little-endian) left bit shift.
	/// [ zz, 0, zz,  2 ]
	/// [ -1, 4, zz, -1 ]
	/// PSRL : (little-endian) right bit shift.
	/// [  1, zz,  3, zz]
	/// [ -1, -1,  7, zz]
	/// PSLLDQ : (little-endian) left byte shift
	/// [ zz,  0,  1,  2,  3,  4,  5,  6]
	/// [ zz, zz, -1, -1,  2,  3,  4, -1]
	/// [ zz, zz, zz, zz, zz, zz, -1,  1]
	/// PSRLDQ : (little-endian) right byte shift
	/// [  5, 6,  7, zz, zz, zz, zz, zz]
	/// [ -1, 5,  6,  7, zz, zz, zz, zz]
	/// [  1, 2, -1, -1, -1, -1, zz, zz]
	static int MatchShuffleAsShift(ref MVT shiftVT, ref int32 opcode, int scalarSizeInBits, Span<int32> mask, int maskOffset, APInt zeroable,
		X86Subtarget subtarget)
	{
		let size = mask.Count;
		int sizeInBits = size * scalarSizeInBits;
		bool CheckZeros(int shift, int scale, bool left)
		{
			for (int i = 0; i < size; i += scale)
			{
				for (int j = 0; j < shift; j++)
				{
					if (!(zeroable[(i + j) + (left ? 0 : (scale - shift))]))
						return false;
				}
			}
			return true;
		}
		int MatchShift(int shift, int scale, bool left, ref MVT shiftVT, ref int32 opcode)
		{
			var scale;
			for (int i = 0; i != size; i += scale)
			{
				int pos = left ? (i + shift) : i;
				int low = left ? i : (i + shift);
				int len = scale - shift;
				if (!IsSequentialOrUndefInRange(mask, pos, len, low + maskOffset))
					return -1;
			}
			int shiftEltBits = scalarSizeInBits * scale;
			let byteShift = shiftEltBits > 64;
			opcode = left ? (byteShift ? X86ISD.VSHLDQ : X86ISD.VSHLI) : (byteShift ? X86ISD.VSRLDQ : X86ISD.VSRLI);
			int shiftAmt = (shift * scalarSizeInBits) / (byteShift ? 8 : 1);
			// Normalize the scale for byte shifts to still produce an i64 element
			// type.
			scale = byteShift ? (scale / 2) : scale;
			// We need to round trip through the appropriate type for the shift.
			let shiftSVT = MVT.Integer(scalarSizeInBits * scale);
			shiftVT = byteShift ? MVT.Vector(MVT.i8, sizeInBits / 8) : MVT.Vector(shiftSVT, size / scale);
			return shiftAmt;
		}
		// SSE/AVX supports logical shifts up to 64-bit integers - so we can just
		// keep doubling the size of the integer elements up to that. We can
		// then shift the elements of the integer vector by whole multiples of
		// their width within the elements of the larger integer vector. Test each
		// multiple to see if we can find a match with the moved element indices
		// and that the shifted in elements are all zeroable.
		int maxWidth = ((sizeInBits == 512) && !subtarget.HasBWI) ? 64 : 128;
		for (int scale = 2; (scale * scalarSizeInBits) <= maxWidth; scale *= 2)
		{
			for (int shift = 1; shift != scale; shift++)
			{
				for (let left in bool[?](true, false))
				{
					if (CheckZeros(shift, scale, left))
					{
						let shiftAmt = MatchShift(shift, scale, left, ref shiftVT, ref opcode);
						if (0 < shiftAmt)
							return shiftAmt;
					}
				}
			}
		}
		// no match
		return -1;
	}

	static SDValue LowerShuffleAsShift(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, APInt zeroable, X86Subtarget subtarget, SelectionDAG dag,
		bool bitwiseOnly)
	{
		let size = mask.Count;
		MVT shiftVT = default;
		var v = v1;
		int32 opcode = 0;
		// Try to match shuffle against V1 shift.
		var shiftAmt = MatchShuffleAsShift(ref shiftVT, ref opcode, type.ScalarBits, mask, 0, zeroable, subtarget);
		// If V1 failed, try to match shuffle against V2 shift.
		if (shiftAmt < 0)
		{
			shiftAmt = MatchShuffleAsShift(ref shiftVT, ref opcode, type.ScalarBits, mask, size, zeroable, subtarget);
			v = v2;
		}
		if (shiftAmt < 0)
			return default;
		if (bitwiseOnly && ((opcode == X86ISD.VSHLDQ) || (opcode == X86ISD.VSRLDQ)))
			return default;
		v = dag.GetBitcast(shiftVT, v);
		v = dag.GetNode(opcode, loc, shiftVT, v, dag.GetTargetConstant((uint64)shiftAmt, loc, MVT.i8));
		return dag.GetBitcast(type, v);
	}

	/// EXTRQ: Extract Len elements from lower half of source, starting at Idx.
	/// Remainder of lower half result is zero and upper half is all undef.
	static bool MatchShuffleAsEXTRQ(MVT type, ref SDValue v1, ref SDValue v2, Span<int32> mask, ref uint64 bitLen, ref uint64 bitIdx, APInt zeroable)
	{
		let size = mask.Count;
		int halfSize = size / 2;
		// Upper half must be undefined.
		if (!IsUndefUpperHalf(mask))
			return false;
		// Determine the extraction length from the part of the
		// lower half that isn't zeroable.
		var len = halfSize;
		for (; len > 0; len--)
		{
			if (!(zeroable[len - 1]))
				break;
		}
		// Attempt to match first Len sequential elements from the lower half.
		SDValue src = default;
		int idx = -1;
		for (int i = 0; i != len; i++)
		{
			var m = mask[i];
			if (m == cSentinelUndef)
				continue;
			let v = (m < size) ? v1 : v2;
			m = (.)(m % size);
			// The extracted elements must start at a valid index and all mask
			// elements must be in the lower half.
			if ((i > m) || (m >= halfSize))
				return false;
			if ((idx < 0) || ((src == v) && (idx == (m - i))))
			{
				src = v;
				idx = m - i;
				continue;
			}
			return false;
		}
		if (!src.IsValid || (idx < 0))
			return false;
		bitLen = (uint64)((len * type.ScalarBits) & 0x3f);
		bitIdx = (uint64)((idx * type.ScalarBits) & 0x3f);
		v1 = src;
		return true;
	}

	/// INSERTQ: Extract lowest Len elements from lower half of second source and
	/// insert over first source, starting at Idx.
	/// { A[0], .., A[Idx-1], B[0], .., B[Len-1], A[Idx+Len], .., UNDEF, ... }
	static bool MatchShuffleAsINSERTQ(MVT type, ref SDValue v1, ref SDValue v2, Span<int32> mask, ref uint64 bitLen, ref uint64 bitIdx)
	{
		let size = mask.Count;
		int halfSize = size / 2;
		// Upper half must be undefined.
		if (!IsUndefUpperHalf(mask))
			return false;
		for (int idx = 0; idx != halfSize; idx++)
		{
			SDValue baseValue = default;
			// Attempt to match first source from mask before insertion point.
			if (IsUndefInRange(mask, 0, idx))
			{
				// EMPTY
			}
			else if (IsSequentialOrUndefInRange(mask, 0, idx, 0))
				baseValue = v1;
			else if (IsSequentialOrUndefInRange(mask, 0, idx, size))
				baseValue = v2;
			else
				continue;
			// Extend the extraction length looking to match both the insertion of
			// the second source and the remaining elements of the first.
			for (int hi = idx + 1; hi <= halfSize; hi++)
			{
				SDValue insert = default;
				int len = hi - idx;
				// Match insertion.
				if (IsSequentialOrUndefInRange(mask, idx, len, 0))
					insert = v1;
				else if (IsSequentialOrUndefInRange(mask, idx, len, size))
					insert = v2;
				else
					continue;
				// Match the remaining elements of the lower half.
				if (IsUndefInRange(mask, hi, halfSize - hi))
				{
					// EMPTY
				}
				else if ((!baseValue.IsValid || (baseValue == v1)) && IsSequentialOrUndefInRange(mask, hi, halfSize - hi, hi))
					baseValue = v1;
				else if ((!baseValue.IsValid || (baseValue == v2)) && IsSequentialOrUndefInRange(mask, hi, halfSize - hi, size + hi))
					baseValue = v2;
				else
					continue;
				bitLen = (uint64)((len * type.ScalarBits) & 0x3f);
				bitIdx = (uint64)((idx * type.ScalarBits) & 0x3f);
				v1 = baseValue;
				v2 = insert;
				return true;
			}
		}
		return false;
	}

	/// Try to lower a vector shuffle using SSE4a EXTRQ/INSERTQ.
	static SDValue LowerShuffleWithSSE4A(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, APInt zeroable, SelectionDAG dag)
	{
		var v1;
		var v2;
		uint64 bitLen = 0;
		uint64 bitIdx = 0;
		if (MatchShuffleAsEXTRQ(type, ref v1, ref v2, mask, ref bitLen, ref bitIdx, zeroable))
			return dag.GetNode(X86ISD.EXTRQI, loc, type, v1, dag.GetTargetConstant(bitLen, loc, MVT.i8), dag.GetTargetConstant(bitIdx, loc, MVT.i8));
		if (MatchShuffleAsINSERTQ(type, ref v1, ref v2, mask, ref bitLen, ref bitIdx))
		{
			return dag.GetNode(X86ISD.INSERTQI, loc, type, v1.IsValid ? v1 : dag.GetUndef(type), v2.IsValid ?
				v2 : dag.GetUndef(type), dag.GetTargetConstant(bitLen, loc, MVT.i8), dag.GetTargetConstant(bitIdx, loc, MVT.i8));
		}
		return default;
	}

	/// Lower a vector shuffle as an any/signed/zero extension.
	/// Given a specific number of elements, element bit width, and extension
	/// stride, produce either an extension based on the available
	/// features of the subtarget. The extended elements are consecutive and
	/// begin and can start from an offsetted element index in the input; to
	/// avoid excess shuffling the offset must either being in the bottom lane
	/// or at the start of a higher lane. All extended elements must be from
	/// the same lane.
	static SDValue LowerShuffleAsSpecificExtension(SDLoc loc, MVT type, int scale, int offset, int32 extOpc, SDValue inputV, Span<int32> mask,
		X86Subtarget subtarget, SelectionDAG dag)
	{
		var scale;
		var offset;
		var inputV;
		int eltBits = type.ScalarBits;
		var numElements = type.Count;
		int numEltsPerLane = 128 / eltBits;
		int offsetLane = offset / numEltsPerLane;
		// Check that an index is in same lane as the base offset.
		bool SafeOffset(int idx) => offsetLane == (idx / numEltsPerLane);
		// Shift along an input so that the offset base moves to the first element.
		SDValue ShuffleOffset(SDValue v)
		{
			if (offset == 0)
				return v;
			let shMask = scope List<int32>()..Resize(numElements, -1);
			for (int i = 0; (i * scale) < numElements; i++)
			{
				int srcIdx = i + offset;
				shMask[i] = (.)(SafeOffset(srcIdx) ? srcIdx : -1);
			}
			return dag.GetVectorShuffle(type, loc, v, dag.GetUndef(type), shMask);
		}
		// Found a valid a/zext mask! Try various lowering strategies based on the
		// input type and available ISA extensions.
		if (subtarget.HasSSE41)
		{
			// Not worth offsetting 128-bit vectors if scale == 2, a pattern using
			// PUNPCK will catch this in a later shuffle match.
			if ((offset != 0) && (scale == 2) && type.Is128BitVector)
				return default;
			let extVT = MVT.Vector(MVT.Integer(eltBits * scale), numElements / scale);
			inputV = dag.GetBitcast(type, inputV);
			inputV = ShuffleOffset(inputV);
			inputV = GetEXTENDVECTORINREG(extOpc, loc, extVT, inputV, dag);
			return dag.GetBitcast(type, inputV);
		}
		inputV = dag.GetBitcast(type, inputV);
		let anyExt = extOpc == ISD.ANY_EXTEND;
		// TODO: Add pre-SSE41 SIGN_EXTEND_VECTOR_INREG handling.
		if (extOpc == ISD.SIGN_EXTEND)
			return default;
		// For any extends we can cheat for larger element sizes and use shuffle
		// instructions that can fold with a load and/or copy.
		if (anyExt && (eltBits == 32))
		{
			int32[?] pshufdMask = .((.)offset, -1, (.)(SafeOffset(offset + 1) ? (offset + 1) : -1), -1);
			return dag.GetBitcast(type, dag.GetNode(X86ISD.PSHUFD, loc, MVT.v4i32, dag.GetBitcast(MVT.v4i32, inputV), GetV4X86ShuffleImm8ForMask(pshufdMask, loc,
				dag)));
		}
		if (anyExt && (eltBits == 16) && (scale > 2))
		{
			int32[?] pshufdMask = .((.)(offset / 2), -1, (.)(SafeOffset(offset + 1) ? ((offset + 1) / 2) : -1), -1);
			inputV = dag.GetNode(X86ISD.PSHUFD, loc, MVT.v4i32, dag.GetBitcast(MVT.v4i32, inputV), GetV4X86ShuffleImm8ForMask(pshufdMask, loc, dag));
			int32[?] pshufwMask = .(1, -1, -1, -1);
			int oddEvenOp = ((offset & 1) != 0) ? X86ISD.PSHUFLW : X86ISD.PSHUFHW;
			return dag.GetBitcast(type, dag.GetNode((.)oddEvenOp, loc, MVT.v8i16, dag.GetBitcast(MVT.v8i16, inputV), GetV4X86ShuffleImm8ForMask(pshufwMask, loc,
				dag)));
		}
		// The SSE4A EXTRQ instruction can efficiently extend the first 2 lanes
		// to 64-bits.
		if (((scale * eltBits) == 64) && (eltBits < 32) && subtarget.HasSSE4A)
		{
			int loIdx = offset * eltBits;
			let lo = dag.GetBitcast(MVT.v2i64, dag.GetNode(X86ISD.EXTRQI, loc, type, inputV, dag.GetTargetConstant((uint64)eltBits, loc, MVT.i8),
				dag.GetTargetConstant((uint64)loIdx, loc, MVT.i8)));
			if (IsUndefUpperHalf(mask) || !SafeOffset(offset + 1))
				return dag.GetBitcast(type, lo);
			int hiIdx = (offset + 1) * eltBits;
			let hi = dag.GetBitcast(MVT.v2i64, dag.GetNode(X86ISD.EXTRQI, loc, type, inputV, dag.GetTargetConstant((uint64)eltBits, loc, MVT.i8),
				dag.GetTargetConstant((uint64)hiIdx, loc, MVT.i8)));
			return dag.GetBitcast(type, dag.GetNode(X86ISD.UNPCKL, loc, MVT.v2i64, lo, hi));
		}
		// If this would require more than 2 unpack instructions to expand, use
		// pshufb when available. We can only use more than 2 unpack instructions
		// when zero extending i8 elements which also makes it easier to use pshufb.
		if ((scale > 4) && (eltBits == 8) && subtarget.HasSSSE3)
		{
			SDValue[16] pshufbMask = ?;
			for (int i = 0; i < 16; i++)
			{
				int idx = offset + (i / scale);
				if (((i % scale) == 0) && SafeOffset(idx))
				{
					pshufbMask[i] = dag.GetConstant((uint64)idx, loc, MVT.i8);
					continue;
				}
				pshufbMask[i] = anyExt ? dag.GetUndef(MVT.i8) : dag.GetConstant(0x80, loc, MVT.i8);
			}
			inputV = dag.GetBitcast(MVT.v16i8, inputV);
			return dag.GetBitcast(type, dag.GetNode(X86ISD.PSHUFB, loc, MVT.v16i8, inputV, dag.GetBuildVector(MVT.v16i8, loc, pshufbMask)));
		}
		// If we are extending from an offset, ensure we start on a boundary that
		// we can unpack from.
		int alignToUnpack = offset % (numElements / scale);
		if (alignToUnpack != 0)
		{
			let shMask = scope List<int32>()..Resize(numElements, -1);
			for (var i = alignToUnpack; i < numElements; i++)
				shMask[i - alignToUnpack] = (.)i;
			inputV = dag.GetVectorShuffle(type, loc, inputV, dag.GetUndef(type), shMask);
			offset -= alignToUnpack;
		}
		// Otherwise emit a sequence of unpacks.
		repeat
		{
			int unpackLoHi = X86ISD.UNPCKL;
			if (offset >= (numElements / 2))
			{
				unpackLoHi = X86ISD.UNPCKH;
				offset -= numElements / 2;
			}
			let inputVT = MVT.Vector(MVT.Integer(eltBits), numElements);
			let ext = anyExt ? dag.GetUndef(inputVT) : GetZeroVector(inputVT, subtarget, dag, loc);
			inputV = dag.GetBitcast(inputVT, inputV);
			inputV = dag.GetNode((.)unpackLoHi, loc, inputVT, inputV, ext);
			scale /= 2;
			eltBits *= 2;
			numElements /= 2;
		}
		while (scale > 1);
		return dag.GetBitcast(type, inputV);
	}

	/// Try to lower a vector shuffle as a zero extension on any microarch.
	/// This routine will try to do everything in its power to cleverly lower
	/// a shuffle which happens to match the pattern of a zero extend. It doesn't
	/// check for the profitability of this lowering,  it tries to aggressively
	/// match this pattern. It will use all of the micro-architectural details it
	/// can to emit an efficient lowering. It handles both blends with all-zero
	/// inputs to explicitly zero-extend and undef-lanes (sometimes undef due to
	/// masking out later).
	/// The reason we have dedicated lowering for zext-style shuffles is that they
	/// are both incredibly common and often quite performance sensitive.
	static SDValue LowerShuffleAsZeroOrAnyExtend(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, APInt zeroable, X86Subtarget subtarget,
		SelectionDAG dag)
	{
		int bits = type.Bits;
		int numLanes = bits / 128;
		let numElements = type.Count;
		int numEltsPerLane = numElements / numLanes;
		// Define a helper function to check a particular ext-scale and lower to it if
		// valid.
		SDValue Lower(int scale)
		{
			SDValue inputV = default;
			var anyExt = true;
			int offset = 0;
			int matches = 0;
			for (int i = 0; i < numElements; i++)
			{
				var m = mask[i];
				if (m < 0)
					continue;
				// Valid anywhere but doesn't tell us anything.
				if ((i % scale) != 0)
				{
					// Each of the extended elements need to be zeroable.
					if (!zeroable[i])
						return default;
					// We no longer are in the anyext case.
					anyExt = false;
					continue;
				}
				// Each of the base elements needs to be consecutive indices into the
				// same input vector.
				let v = (m < numElements) ? v1 : v2;
				m = (.)(m % numElements);
				if (!inputV.IsValid)
				{
					inputV = v;
					offset = m - (i / scale);
				}
				else if (inputV != v)
					return default;
				// Flip-flopping inputs.
				// Offset must start in the lowest 128-bit lane or at the start of an
				// upper lane.
				// FIXME: Is it ever worth allowing a negative base offset?
				if (!(((0 <= offset) && (offset < numEltsPerLane)) || ((offset % numEltsPerLane) == 0)))
					return default;
				// If we are offsetting, all referenced entries must come from the same
				// lane.
				if ((offset != 0) && ((offset / numEltsPerLane) != (m / numEltsPerLane)))
					return default;
				if ((m % numElements) != (offset + (i / scale)))
					return default;
				// Non-consecutive strided elements.
				matches++;
			}
			// If we fail to find an input, we have a zero-shuffle which should always
			// have already been handled.
			// FIXME: Maybe handle this here in case during blending we end up with one?
			if (!inputV.IsValid)
				return default;
			// If we are offsetting, don't extend if we only match a single input, we
			// can always do better by using a basic PSHUF or PUNPCK.
			if ((offset != 0) && (matches < 2))
				return default;
			int32 extOpc = anyExt ? ISD.ANY_EXTEND : ISD.ZERO_EXTEND;
			return LowerShuffleAsSpecificExtension(loc, type, scale, offset, extOpc, inputV, mask, subtarget, dag);
		}
		// The widest scale possible for extending is to a 64-bit integer.
		int numExtElements = bits / 64;
		// Each iteration, try extending the elements half as much, but into twice as
		// many elements.
		for (; numExtElements < numElements; numExtElements *= 2)
		{
			let v = Lower(numElements / numExtElements);
			if (v.IsValid)
				return v;
		}
		// General extends failed, but 128-bit vectors may be able to use MOVQ.
		if (bits != 128)
			return default;
		// Returns one of the source operands if the shuffle can be reduced to a
		// MOVQ, copying the lower 64-bits and zero-extending to the upper 64-bits.
		SDValue CanZExtLowHalf()
		{
			for (int i = numElements / 2; i != numElements; i++)
			{
				if (!zeroable[i])
					return default;
			}
			if (IsSequentialOrUndefInRange(mask, 0, numElements / 2, 0))
				return v1;
			if (IsSequentialOrUndefInRange(mask, 0, numElements / 2, numElements))
				return v2;
			return default;
		}
		var v = CanZExtLowHalf();
		if (v.IsValid)
		{
			v = dag.GetBitcast(MVT.v2i64, v);
			v = dag.GetNode(X86ISD.VZEXT_MOVL, loc, MVT.v2i64, v);
			return dag.GetBitcast(type, v);
		}
		// No viable ext lowering found.
		return default;
	}

	/// Try to get a scalar value for a specific element of a vector.
	/// Looks through BUILD_VECTOR and SCALAR_TO_VECTOR nodes to find a scalar.
	static SDValue GetScalarValueForVectorElement(SDValue v, int idx, SelectionDAG dag)
	{
		var v;
		let type = v.SimpleType;
		let eltVT = type.Scalar;
		v = SDPattern.PeekThroughBitcasts(v);
		// If the bitcasts shift the element size, we can't extract an equivalent
		// element from it.
		let newVT = v.SimpleType;
		if (!newVT.IsVector || (newVT.ScalarBits != type.ScalarBits))
			return default;
		if ((v.Opcode == ISD.BUILD_VECTOR) || ((idx == 0) && (v.Opcode == ISD.SCALAR_TO_VECTOR)))
		{
			// Ensure the scalar operand is the same size as the destination.
			// FIXME: Add support for scalar truncation where possible.
			let s = v[idx];
			if (eltVT.Bits == s.SimpleType.Bits)
				return dag.GetBitcast(eltVT, s);
		}
		return default;
	}

	/// Helper to test for a load that can be folded with x86 shuffles.
	/// This is particularly important because the set of instructions varies
	/// significantly based on whether the operand is a load or not.
	static bool IsShuffleFoldableLoad(SDValue v) => v.HasOneUse && SDPattern.IsNonExtLoad(SDPattern.PeekThroughOneUseBitcasts(v).mNode);

	static bool IsSoftF16(EVT type, X86Subtarget subtarget)
	{
		let eltVT = type.Scalar;
		return ((eltVT == MVT.bf16) && !subtarget.HasAVX10_2) || ((eltVT == MVT.f16) && !subtarget.HasFP16);
	}

	/// Try to lower insertion of a single element into a zero vector.
	/// This is a common pattern that we have especially efficient patterns to lower
	/// across all subtarget feature sets.
	static SDValue LowerShuffleAsElementInsertion(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, APInt zeroable, X86Subtarget subtarget,
		SelectionDAG dag)
	{
		var v1;
		var v2;
		var extVT = type;
		let eltVT = type.Scalar;
		let numElts = type.Count;
		int eltBits = type.ScalarBits;
		if (IsSoftF16(eltVT, subtarget))
			return default;
		int v2Index = FindIf(mask, scope (m) => m >= mask.Count);
		let isV1Constant = GetTargetConstantFromNode(v1) != null;
		var isV1Zeroable = true;
		let size = mask.Count;
		for (int i = 0; i < size; i++)
		{
			if ((i != v2Index) && !zeroable[i])
			{
				isV1Zeroable = false;
				break;
			}
		}
		// Bail if a non-zero V1 isn't used in place.
		if (!isV1Zeroable)
		{
			let v1Mask = scope List<int32>(mask);
			v1Mask[v2Index] = -1;
			if (!IsNoopShuffleMask(v1Mask))
				return default;
		}
		// Check for a single input from a SCALAR_TO_VECTOR node.
		// FIXME: All of this should be canonicalized into INSERT_VECTOR_ELT and
		// all the smarts here sunk into that routine. However, the current
		// lowering of BUILD_VECTOR makes that nearly impossible until the old
		// vector shuffle lowering is dead.
		var v2s = GetScalarValueForVectorElement(v2, mask[v2Index] - mask.Count, dag);
		if (v2s.IsValid && dag.mTLI.IsTypeLegal(v2s.Type))
		{
			// We need to zext the scalar if it is smaller than an i32.
			v2s = dag.GetBitcast(eltVT, v2s);
			if ((eltVT == MVT.i8) || ((eltVT == MVT.i16) && !subtarget.HasFP16))
			{
				// Using zext to expand a narrow element won't work for non-zero
				// insertions. But we can use a masked constant vector if we're
				// inserting V2 into the bottom of V1.
				if (!isV1Zeroable && !(isV1Constant && (v2Index == 0)))
					return default;
				// Zero-extend directly to i32.
				extVT = MVT.Vector(MVT.i32, extVT.Bits / 32);
				v2s = dag.GetNode(ISD.ZERO_EXTEND, loc, MVT.i32, v2s);
				// If we're inserting into a constant, mask off the inserted index
				// and OR with the zero-extended scalar.
				if (!isV1Zeroable)
				{
					let bits = scope List<APInt>()..Resize(numElts, APInt.AllOnes(eltBits));
					bits[v2Index] = APInt.Zero(eltBits);
					let bitMask = GetConstVector(bits, type, dag, loc);
					v1 = dag.GetNode(ISD.AND, loc, type, v1, bitMask);
					v2 = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, extVT, v2s);
					v2 = dag.GetBitcast(type, dag.GetNode(X86ISD.VZEXT_MOVL, loc, extVT, v2));
					return dag.GetNode(ISD.OR, loc, type, v1, v2);
				}
			}
			v2 = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, extVT, v2s);
		}
		else if ((mask[v2Index] != mask.Count) || (eltVT == MVT.i8) || ((eltVT == MVT.i16) && !subtarget.HasAVX10_2))
		{
			// Either not inserting from the low element of the input or the input
			// element size is too small to use VZEXT_MOVL to clear the high bits.
			return default;
		}
		if (!isV1Zeroable)
		{
			// If V1 can't be treated as a zero vector we have fewer options to lower
			// this. We can't support integer vectors or non-zero targets cheaply.
			if (!type.IsFloatingPoint || (v2Index != 0))
				return default;
			if (!type.Is128BitVector)
				return default;
			// Otherwise, use MOVSD, MOVSS or MOVSH.
			int32 movOpc = 0;
			if (eltVT == MVT.f16)
				movOpc = X86ISD.MOVSH;
			else if (eltVT == MVT.f32)
				movOpc = X86ISD.MOVSS;
			else if (eltVT == MVT.f64)
				movOpc = X86ISD.MOVSD;
			else
				Runtime.FatalError("Unsupported floating point element type to handle!");
			return dag.GetNode(movOpc, loc, extVT, v1, v2);
		}
		// This lowering only works for the low element with floating point vectors.
		if (type.IsFloatingPoint && (v2Index != 0))
			return default;
		v2 = dag.GetNode(X86ISD.VZEXT_MOVL, loc, extVT, v2);
		if (extVT != type)
			v2 = dag.GetBitcast(type, v2);
		if (v2Index != 0)
		{
			// If we have 4 or fewer lanes we can cheaply shuffle the element into
			// the desired position. Otherwise it is more efficient to do a vector
			// shift left. We know that we can do a vector shift left because all
			// the inputs are zero.
			if (type.IsFloatingPoint || (numElts <= 4))
			{
				let v2Shuffle = scope List<int32>()..Resize(mask.Count, 1);
				v2Shuffle[v2Index] = 0;
				v2 = dag.GetVectorShuffle(type, loc, v2, dag.GetUndef(type), v2Shuffle);
			}
			else
			{
				v2 = dag.GetBitcast(MVT.v16i8, v2);
				v2 = dag.GetNode(X86ISD.VSHLDQ, loc, MVT.v16i8, v2, dag.GetTargetConstant((uint64)((v2Index * eltBits) / 8), loc, MVT.i8));
				v2 = dag.GetBitcast(type, v2);
			}
		}
		return v2;
	}

	/// Try to lower broadcast of a single - truncated - integer element,
	/// coming from a scalar_to_vector/build_vector node \p V0 with larger elements.
	/// This assumes we have AVX2.
	static SDValue LowerShuffleAsTruncBroadcast(SDLoc loc, MVT type, SDValue v0, int broadcastIdx, X86Subtarget subtarget, SelectionDAG dag)
	{
		let eltVT = type.Scalar;
		let v0vt = v0.SimpleType;
		let v0EltVT = v0vt.Scalar;
		if (!v0EltVT.IsInteger)
			return default;
		int eltSize = eltVT.Bits;
		int v0EltSize = v0EltVT.Bits;
		// This is only a truncation if the original element type is larger.
		if (v0EltSize <= eltSize)
			return default;
		int32 v0Opc = v0.Opcode;
		int scale = v0EltSize / eltSize;
		int v0BroadcastIdx = broadcastIdx / scale;
		if (((v0Opc != ISD.SCALAR_TO_VECTOR) || (v0BroadcastIdx != 0)) && (v0Opc != ISD.BUILD_VECTOR))
			return default;
		var scalar = v0[v0BroadcastIdx];
		// If we're extracting non-least-significant bits, shift so we can truncate.
		// Hopefully, we can fold away the trunc/srl/load into the broadcast.
		// Even if we can't (and !isShuffleFoldableLoad(Scalar)), prefer
		// vpbroadcast+vmovd+shr to vpshufb(m)+vmovd.
		int offsetIdx = broadcastIdx % scale;
		if (offsetIdx != 0)
			scalar = dag.GetNode(ISD.SRL, loc, scalar.Type, scalar, dag.GetConstant((uint64)(offsetIdx * eltSize), loc, MVT.i8));
		return dag.GetNode(X86ISD.VBROADCAST, loc, type, dag.GetNode(ISD.TRUNCATE, loc, eltVT, scalar));
	}

	/// Test whether this can be lowered with a single SHUFPS instruction.
	/// This is used to disable more specialized lowerings when the shufps lowering
	/// will happen to be efficient.
	static bool IsSingleSHUFPSMask(Span<int32> mask)
	{
		// This routine only handles 128-bit shufps.
		// To lower with a single SHUFPS we need to have the low half and high half
		// each requiring a single input.
		if ((mask[0] >= 0) && (mask[1] >= 0) && ((mask[0] < 4) != (mask[1] < 4)))
			return false;
		if ((mask[2] >= 0) && (mask[3] >= 0) && ((mask[2] < 4) != (mask[3] < 4)))
			return false;
		return true;
	}

	/// Test whether the specified input (0 or 1) is in-place blended by the
	/// given mask.
	/// This returns true if the elements from a particular input are already in the
	/// slot required by the given mask and require no permutation.
	static bool IsShuffleMaskInputInPlace(int input, Span<int32> mask)
	{
		let size = mask.Count;
		for (int i = 0; i < size; i++)
		{
			if ((mask[i] >= 0) && ((mask[i] / size) == input) && ((mask[i] % size) != i))
				return false;
		}
		return true;
	}

	/// Test whether the specified input (0 or 1) is a broadcast/splat blended by
	/// the given mask.
	static bool IsShuffleMaskInputBroadcastable(int input, Span<int32> mask, int broadcastableElement = 0)
	{
		let size = mask.Count;
		for (int i = 0; i < size; i++)
		{
			if ((mask[i] >= 0) && ((mask[i] / size) == input) && ((mask[i] % size) != broadcastableElement))
				return false;
		}
		return true;
	}

	/// If we are extracting two 128-bit halves of a vector and shuffling the
	/// result, match that to a 256-bit AVX2 vperm* instruction to avoid a
	/// multi-shuffle lowering.
	static SDValue LowerShuffleOfExtractsAsVperm(SDLoc loc, SDValue n0, SDValue n1, Span<int32> mask, SelectionDAG dag)
	{
		let type = n0.SimpleType;
		// Check that both sources are extracts of the same source vector.
		if ((n0.Opcode != ISD.EXTRACT_SUBVECTOR) || (n1.Opcode != ISD.EXTRACT_SUBVECTOR) || (n0[0] != n1[0]) || !n0.HasOneUse || !n1.HasOneUse)
			return default;
		let wideVec = n0[0];
		let wideVT = wideVec.SimpleType;
		if (!wideVT.Is256BitVector)
			return default;
		// Match extracts of each half of the wide source vector. Commute the shuffle
		// if the extract of the low half is N1.
		let numElts = type.Count;
		let newMask = scope List<int32>(mask);
		let extIndex0 = n0.GetConstantOperandAPInt(1);
		let extIndex1 = n1.GetConstantOperandAPInt(1);
		if ((extIndex1 == 0) && (extIndex0 == ((uint64)numElts)))
			ShuffleVectorSDNode.CommuteMask(newMask);
		else if ((extIndex0 != 0) || (extIndex1 != ((uint64)numElts)))
			return default;
		// Final bailout: if the mask is simple, we are better off using an extract
		// and a simple narrow shuffle. Prefer extract+unpack(h/l)ps to vpermps
		// because that avoids a constant load from memory.
		if ((numElts == 4) && (IsSingleSHUFPSMask(newMask) || Is128BitUnpackShuffleMask(newMask, dag)))
			return default;
		// Extend the shuffle mask with undef elements.
		AddRepeated<int32>(newMask, numElts, -1);
		// shuf (extract X, 0), (extract X, 4), M --> extract (shuf X, undef, M'), 0
		let shuf = dag.GetVectorShuffle(wideVT, loc, wideVec, dag.GetUndef(wideVT), newMask);
		// This is free: ymm -> xmm.
		return dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, shuf, dag.GetVectorIdxConstant(0, loc));
	}

	/// Try to lower broadcast of a single element.
	/// For convenience, this code also bundles all of the subtarget feature set
	/// filtering. While a little annoying to re-dispatch on type here, there isn't
	/// a convenient way to factor it out.
	static SDValue LowerShuffleAsBroadcast(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, X86Subtarget subtarget, SelectionDAG dag)
	{
		let eltVT = type.Scalar;
		if (!((subtarget.HasSSE3 && (type == MVT.v2f64)) || (subtarget.HasAVX && ((eltVT == MVT.f64) || (eltVT == MVT.f32))) || (subtarget.HasAVX2 &&
			(type.IsInteger || (eltVT == MVT.f16)))))
			return default;
		// With MOVDDUP (v2f64) we can broadcast from a register or a load, otherwise
		// we can only broadcast from a register with AVX2.
		int numEltBits = type.ScalarBits;
		int32 opcode = ((type == MVT.v2f64) && !subtarget.HasAVX2) ? X86ISD.MOVDDUP : X86ISD.VBROADCAST;
		let broadcastFromReg = (opcode == X86ISD.MOVDDUP) || subtarget.HasAVX2;
		// Check that the mask is a broadcast.
		var broadcastIdx = VectorUtils.GetSplatIndex(mask);
		if (broadcastIdx < 0)
		{
			// Check for hidden broadcast.
			let broadcastMask = scope List<int32>()..Resize(type.Count, 0);
			if (!IsShuffleEquivalent(mask, broadcastMask, v1, v2))
				return default;
			broadcastIdx = 0;
		}
		int numActiveElts = CountIf(mask, scope (m) => m >= 0);
		// Go up the chain of (vector) values to find a scalar load that we can
		// combine with the broadcast.
		// TODO: Combine this logic with findEltLoadSrc() used by
		//       EltsFromConsecutiveLoads().
		int bitOffset = broadcastIdx * numEltBits;
		var v = v1;
		for (; ; )
		{
			switch (v.Opcode)
			{
			case ISD.BITCAST:
				v = v[0];
				continue;
			case ISD.CONCAT_VECTORS:
				int opBitWidth = v[0].Bits;
				int opIdx = bitOffset / opBitWidth;
				v = v[opIdx];
				bitOffset %= opBitWidth;
				continue;
			case ISD.EXTRACT_SUBVECTOR:
				// The extraction index adds to the existing offset.
				int eltBitWidth = v.ScalarBits;
				int idx = (int)v.GetConstantOperand(1);
				int beginOffset = idx * eltBitWidth;
				bitOffset += beginOffset;
				v = v[0];
				continue;
			case ISD.INSERT_SUBVECTOR:
				let vOuter = v[0];
				let vInner = v[1];
				int eltBitWidth = vOuter.ScalarBits;
				int idx = (int)v.GetConstantOperand(2);
				let numSubElts = vInner.SimpleType.Count;
				int beginOffset = idx * eltBitWidth;
				int endOffset = beginOffset + (numSubElts * eltBitWidth);
				if ((beginOffset <= bitOffset) && (bitOffset < endOffset))
				{
					bitOffset -= beginOffset;
					v = vInner;
				}
				else
					v = vOuter;
				continue;
			}
			break;
		}
		broadcastIdx = bitOffset / numEltBits;
		// Do we need to bitcast the source to retrieve the original broadcast index?
		let bitCastSrc = v.ScalarBits != numEltBits;
		// Check if this is a broadcast of a scalar. We special case lowering
		// for scalars so that we can more effectively fold with loads.
		// If the original value has a larger element type than the shuffle, the
		// broadcast element is in essence truncated. Make that explicit to ease
		// folding.
		if (bitCastSrc && type.IsInteger)
		{
			let truncBroadcast = LowerShuffleAsTruncBroadcast(loc, type, v, broadcastIdx, subtarget, dag);
			if (truncBroadcast.IsValid)
				return truncBroadcast;
		}
		// Also check the simpler case, where we can directly reuse the scalar.
		if (!bitCastSrc && (((v.Opcode == ISD.BUILD_VECTOR) && v.HasOneUse) || ((v.Opcode == ISD.SCALAR_TO_VECTOR) && (broadcastIdx == 0))))
		{
			v = v[broadcastIdx];
			// If we can't broadcast from a register, check that the input is a load.
			if (!broadcastFromReg && !IsShuffleFoldableLoad(v))
				return default;
		}
		else if (SDPattern.IsNormalLoad(v.mNode) && ((LoadSDNode)v.mNode).IsSimple)
		{
			// We do not check for one-use of the vector load because a broadcast load
			// is expected to be a win for code size, register pressure, and possibly
			// uops even if the original vector load is not eliminated.
			// Reduce the vector load and shuffle to a broadcasted scalar load.
			let ld = (LoadSDNode)v.mNode;
			let baseAddr = ld.BasePtr;
			let svt = type.Scalar;
			int offset = broadcastIdx * EVT(svt).StoreSize;
			let newAddr = dag.GetMemBasePlusOffset(baseAddr, (uint64)offset, loc);
			// Directly form VBROADCAST_LOAD if we're using VBROADCAST opcode rather
			// than MOVDDUP.
			// FIXME: Should we add VBROADCAST_LOAD isel patterns for pre-AVX?
			if (opcode == X86ISD.VBROADCAST)
			{
				let tys = dag.GetVTList(type, MVT.Other);
				SDValue[?] ops = .(ld.Chain, newAddr);
				v = dag.GetMemIntrinsicNode(X86ISD.VBROADCAST_LOAD, loc, tys, ops, svt, GetPartOfAccess(dag, ld.mMMO, offset, EVT(svt).StoreSize));
				dag.MakeEquivalentMemoryOrdering(ld, v);
				return dag.GetBitcast(type, v);
			}
			v = dag.GetLoad(svt, loc, ld.Chain, newAddr, GetPartOfAccess(dag, ld.mMMO, offset, EVT(svt).StoreSize));
			dag.MakeEquivalentMemoryOrdering(ld, v);
		}
		else if (!broadcastFromReg)
		{
			// We can't broadcast from a vector register.
			return default;
		}
		else if (bitOffset != 0)
		{
			// We can only broadcast from the zero-element of a vector register,
			// but it can be advantageous to broadcast from the zero-element of a
			// subvector.
			if (!type.Is256BitVector && !type.Is512BitVector)
				return default;
			// VPERMQ/VPERMPD can perform the cross-lane shuffle directly.
			if ((type == MVT.v4f64) || (type == MVT.v4i64))
				return default;
			// If we are broadcasting an element from the lowest 128-bit subvector, try
			// to move the element in position.
			if ((bitOffset < 128) && (numActiveElts > 1) && (v.ScalarBits == numEltBits))
			{
				let extractMask = scope List<int32>()..Resize(128 / numEltBits, cSentinelUndef);
				extractMask[0] = (.)(bitOffset / v.ScalarBits);
				v = ExtractSubVector(v, 0, dag, loc, 128);
				v = dag.GetVectorShuffle(v.Type, loc, v, v, extractMask);
			}
			else
			{
				// Only broadcast the zero-element of a 128-bit subvector.
				if ((bitOffset % 128) != 0)
					return default;
				int extractIdx = bitOffset / v.ScalarBits;
				v = Extract128BitVector(v, extractIdx, dag, loc);
			}
		}
		// On AVX we can use VBROADCAST directly for scalar sources.
		if ((opcode == X86ISD.MOVDDUP) && !v.Type.IsVector)
		{
			v = dag.GetBitcast(MVT.f64, v);
			if (subtarget.HasAVX)
			{
				v = dag.GetNode(X86ISD.VBROADCAST, loc, MVT.v2f64, v);
				return dag.GetBitcast(type, v);
			}
			v = dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v2f64, v);
		}
		// If this is a scalar, do the broadcast on this type and bitcast.
		if (!v.Type.IsVector)
		{
			let broadcastVT = MVT.Vector(v.SimpleType, type.Count);
			return dag.GetBitcast(type, dag.GetNode(opcode, loc, broadcastVT, v));
		}
		// We only support broadcasting from 128-bit vectors to minimize the
		// number of patterns we need to deal with in isel. So extract down to
		// 128-bits, removing as many bitcasts as possible.
		if (v.Bits > 128)
			v = Extract128BitVector(SDPattern.PeekThroughBitcasts(v), 0, dag, loc);
		// Otherwise cast V to a vector with the same element type as VT, but
		// possibly narrower than VT. Then perform the broadcast.
		int numSrcElts = v.Bits / numEltBits;
		let castVT = MVT.Vector(type.Scalar, numSrcElts);
		return dag.GetNode(opcode, loc, type, dag.GetBitcast(castVT, v));
	}

	/// Check for whether we can use INSERTPS to perform the shuffle. We only use
	/// INSERTPS when the V1 elements are already in the correct locations
	/// because otherwise we can just always use two SHUFPS instructions which
	/// are much smaller to encode than a SHUFPS and an INSERTPS. We can also
	/// perform INSERTPS if a single V1 element is out of place and all V2
	/// elements are zeroable.
	static bool MatchShuffleAsInsertPS(ref SDValue v1, ref SDValue v2, ref int insertPSMask, APInt zeroable, Span<int32> mask, SelectionDAG dag)
	{
		// Attempt to match INSERTPS with one element from VA or VB being
		// inserted into VA (or undef). If successful, V1, V2 and InsertPSMask
		// are updated.
		bool MatchAsInsertPS(SDValue va, SDValue vb, Span<int32> candidateMask)
		{
			var vb;
			var va;
			int zMask = 0;
			int vaDstIndex = -1;
			int vbDstIndex = -1;
			var vaUsedInPlace = false;
			for (int i = 0; i < 4; i++)
			{
				// Synthesize a zero mask from the zeroable elements (includes undefs).
				if (zeroable[i])
				{
					zMask |= 1 << i;
					continue;
				}
				// Flag if we use any VA inputs in place.
				if (i == candidateMask[i])
				{
					vaUsedInPlace = true;
					continue;
				}
				// We can only insert a single non-zeroable element.
				if ((vaDstIndex >= 0) || (vbDstIndex >= 0))
					return false;
				if (candidateMask[i] < 4)
				{
					// VA input out of place for insertion.
					vaDstIndex = i;
				}
				else
				{
					// VB input for insertion.
					vbDstIndex = i;
				}
			}
			// Don't bother if we have no (non-zeroable) element for insertion.
			if ((vaDstIndex < 0) && (vbDstIndex < 0))
				return false;
			// Determine element insertion src/dst indices. The src index is from the
			// start of the inserted vector, not the start of the concatenated vector.
			int vbSrcIndex = 0;
			if (vaDstIndex >= 0)
			{
				// If we have a VA input out of place, we use VA as the V2 element
				// insertion and don't use the original V2 at all.
				vbSrcIndex = candidateMask[vaDstIndex];
				vbDstIndex = vaDstIndex;
				vb = va;
			}
			else
				vbSrcIndex = candidateMask[vbDstIndex] - 4;
			// If no V1 inputs are used in place, then the result is created only from
			// the zero mask and the V2 insertion - so remove V1 dependency.
			if (!vaUsedInPlace)
				va = dag.GetUndef(MVT.v4f32);
			// Update V1, V2 and InsertPSMask accordingly.
			v1 = va;
			v2 = vb;
			// Insert the V2 element into the desired position.
			insertPSMask = ((vbSrcIndex << 6) | (vbDstIndex << 4)) | zMask;
			return true;
		}
		if (MatchAsInsertPS(v1, v2, mask))
			return true;
		// Commute and try again.
		let commutedMask = scope List<int32>(mask);
		ShuffleVectorSDNode.CommuteMask(commutedMask);
		if (MatchAsInsertPS(v2, v1, commutedMask))
			return true;
		return false;
	}

	static SDValue LowerShuffleAsInsertPS(SDLoc loc, SDValue v1, SDValue v2, Span<int32> mask, APInt zeroable, SelectionDAG dag)
	{
		var v1;
		var v2;
		// Attempt to match the insertps pattern.
		int insertPSMask = 0;
		if (!MatchShuffleAsInsertPS(ref v1, ref v2, ref insertPSMask, zeroable, mask, dag))
			return default;
		// Insert the V2 element into the desired position.
		return dag.GetNode(X86ISD.INSERTPS, loc, MVT.v4f32, v1, v2, dag.GetTargetConstant((uint64)insertPSMask, loc, MVT.i8));
	}
}
