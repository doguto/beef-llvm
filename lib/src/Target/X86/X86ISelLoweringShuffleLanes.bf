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
	/// Generic routine to split vector shuffle into half-sized shuffles.
	/// This routine just extracts two subvectors, shuffles them independently, and
	/// then concatenates them back together. This should work effectively with all
	/// AVX vector shuffle types.
	static SDValue SplitAndLowerShuffle(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, SelectionDAG dag, bool simpleOnly)
	{
		// If this came from the AVX1 v8i32 -> v8f32 bitcast, split using v4i32.
		if (type == MVT.v8f32)
		{
			let bc1 = SDPattern.PeekThroughBitcasts(v1);
			let bc2 = SDPattern.PeekThroughBitcasts(v2);
			if ((bc1.Type == MVT.v8i32) && (bc2.Type == MVT.v8i32))
			{
				let split = SplitAndLowerShuffle(loc, MVT.v8i32, bc1, bc2, mask, dag, simpleOnly);
				if (split.IsValid)
					return dag.GetBitcast(type, split);
			}
		}
		let loMask = mask.Slice(0, mask.Count / 2);
		let hiMask = mask.Slice(mask.Count / 2);
		let numElements = type.Count;
		int splitNumElements = numElements / 2;
		let scalarVT = type.Scalar;
		let splitVT = MVT.Vector(scalarVT, splitNumElements);
		// Use splitVector/extractSubVector so that split build-vectors just build two
		// narrower build vectors. This helps shuffling with splats and zeros.
		(SDValue, SDValue) SplitInput(SDValue v)
		{
			SDValue loV = default;
			SDValue hiV = default;
			(loV, hiV) = SplitVector(SDPattern.PeekThroughBitcasts(v), dag, loc);
			return (dag.GetBitcast(splitVT, loV), dag.GetBitcast(splitVT, hiV));
		}
		SDValue loV1 = default;
		SDValue hiV1 = default;
		SDValue loV2 = default;
		SDValue hiV2 = default;
		(loV1, hiV1) = SplitInput(v1);
		(loV2, hiV2) = SplitInput(v2);
		// Now create two 4-way blends of these half-width vectors.
		void GetHalfBlendPiecesReq(Span<int32> halfMask, ref bool useLoV1, ref bool useHiV1, ref bool useLoV2, ref bool useHiV2)
		{
			useLoV1 = useHiV1 = useLoV2 = useHiV2 = false;
			for (int i = 0; i < splitNumElements; i++)
			{
				let m = halfMask[i];
				if (m >= numElements)
				{
					if (m >= (numElements + splitNumElements))
						useHiV2 = true;
					else
						useLoV2 = true;
				}
				else if (m >= 0)
				{
					if (m >= splitNumElements)
						useHiV1 = true;
					else
						useLoV1 = true;
				}
			}
		}
		bool CheckHalfBlendUsable(Span<int32> halfMask)
		{
			if (!simpleOnly)
				return true;
			bool useLoV1 = false;
			bool useHiV1 = false;
			bool useLoV2 = false;
			bool useHiV2 = false;
			GetHalfBlendPiecesReq(halfMask, ref useLoV1, ref useHiV1, ref useLoV2, ref useHiV2);
			return !(useHiV1 || useHiV2);
		}
		SDValue HalfBlend(Span<int32> halfMask)
		{
			let v1BlendMask = scope List<int32>()..Resize(splitNumElements, -1);
			let v2BlendMask = scope List<int32>()..Resize(splitNumElements, -1);
			let blendMask = scope List<int32>()..Resize(splitNumElements, -1);
			for (int i = 0; i < splitNumElements; i++)
			{
				let m = halfMask[i];
				if (m >= numElements)
				{
					v2BlendMask[i] = (.)(m - numElements);
					blendMask[i] = (.)(splitNumElements + i);
				}
				else if (m >= 0)
				{
					v1BlendMask[i] = m;
					blendMask[i] = (.)i;
				}
			}
			bool useLoV1 = false;
			bool useHiV1 = false;
			bool useLoV2 = false;
			bool useHiV2 = false;
			GetHalfBlendPiecesReq(halfMask, ref useLoV1, ref useHiV1, ref useLoV2, ref useHiV2);
			// Because the lowering happens after all combining takes place, we need to
			// manually combine these blend masks as much as possible so that we create
			// a minimal number of high-level vector shuffle nodes.
			// First try just blending the halves of V1 or V2.
			if (!useLoV1 && !useHiV1 && !useLoV2 && !useHiV2)
				return dag.GetUndef(splitVT);
			if (!useLoV2 && !useHiV2)
				return dag.GetVectorShuffle(splitVT, loc, loV1, hiV1, v1BlendMask);
			if (!useLoV1 && !useHiV1)
				return dag.GetVectorShuffle(splitVT, loc, loV2, hiV2, v2BlendMask);
			SDValue v1Blend = default;
			SDValue v2Blend = default;
			if (useLoV1 && useHiV1)
				v1Blend = dag.GetVectorShuffle(splitVT, loc, loV1, hiV1, v1BlendMask);
			else
			{
				// We only use half of V1 so map the usage down into the final blend mask.
				v1Blend = useLoV1 ? loV1 : hiV1;
				for (int i = 0; i < splitNumElements; i++)
				{
					if ((blendMask[i] >= 0) && (blendMask[i] < splitNumElements))
						blendMask[i] = (.)(v1BlendMask[i] - (useLoV1 ? 0 : splitNumElements));
				}
			}
			if (useLoV2 && useHiV2)
				v2Blend = dag.GetVectorShuffle(splitVT, loc, loV2, hiV2, v2BlendMask);
			else
			{
				// We only use half of V2 so map the usage down into the final blend mask.
				v2Blend = useLoV2 ? loV2 : hiV2;
				for (int i = 0; i < splitNumElements; i++)
				{
					if (blendMask[i] >= splitNumElements)
						blendMask[i] = (.)(v2BlendMask[i] + (useLoV2 ? splitNumElements : 0));
				}
			}
			return dag.GetVectorShuffle(splitVT, loc, v1Blend, v2Blend, blendMask);
		}
		if (!CheckHalfBlendUsable(loMask) || !CheckHalfBlendUsable(hiMask))
			return default;
		let lo = HalfBlend(loMask);
		let hi = HalfBlend(hiMask);
		return dag.GetNode(ISD.CONCAT_VECTORS, loc, type, lo, hi);
	}

	/// Either split a vector in halves or decompose the shuffles and the
	/// blend/unpack.
	/// This is provided as a good fallback for many lowerings of non-single-input
	/// shuffles with more than one 128-bit lane. In those cases, we want to select
	/// between splitting the shuffle into 128-bit components and stitching those
	/// back together vs. extracting the single-input shuffles and blending those
	/// results.
	static SDValue LowerShuffleAsSplitOrBlend(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, APInt zeroable, X86Subtarget subtarget,
		SelectionDAG dag)
	{
		let size = mask.Count;
		// If this can be modeled as a broadcast of two elements followed by a blend,
		// prefer that lowering. This is especially important because broadcasts can
		// often fold with memory operands.
		bool DoBothBroadcast()
		{
			int v1BroadcastIdx = -1;
			int v2BroadcastIdx = -1;
			for (let m in mask)
			{
				if (m >= size)
				{
					if (v2BroadcastIdx < 0)
						v2BroadcastIdx = m - size;
					else if (((m - size) != v2BroadcastIdx) && !IsElementEquivalent(size, v2, v2, m - size, v2BroadcastIdx))
						return false;
				}
				else if (m >= 0)
				{
					if (v1BroadcastIdx < 0)
						v1BroadcastIdx = m;
					else if ((m != v1BroadcastIdx) && !IsElementEquivalent(size, v1, v1, m, v1BroadcastIdx))
						return false;
				}
			}
			return true;
		}
		if (DoBothBroadcast())
			return LowerShuffleAsDecomposedShuffleMerge(loc, type, v1, v2, mask, zeroable, subtarget, dag);
		// If the inputs all stem from a single 128-bit lane of each input, then we
		// split them rather than blending because the split will decompose to
		// unusually few instructions.
		int laneCount = type.Bits / 128;
		int laneSize = size / laneCount;
		// One bit for each lane of each input.
		int[2] laneInputs = default;
		for (int i = 0; i < size; i++)
		{
			if (mask[i] >= 0)
				laneInputs[mask[i] / size] |= 1 << ((mask[i] % size) / laneSize);
		}
		if ((APInt(64, (uint64)laneInputs[0]).PopCount() <= 1) && (APInt(64, (uint64)laneInputs[1]).PopCount() <= 1))
			return SplitAndLowerShuffle(loc, type, v1, v2, mask, dag, false);
		// Without AVX2, if we can freely split the subvectors then we're better off
		// performing half width shuffles.
		if (!subtarget.HasAVX2)
		{
			let bc1 = SDPattern.PeekThroughBitcasts(v1);
			let bc2 = SDPattern.PeekThroughBitcasts(v2);
			let splatOrSplitV1 = IsFreeToSplitVector(bc1, dag) || dag.IsSplatValue(bc1, true);
			let splatOrSplitV2 = IsFreeToSplitVector(bc2, dag) || dag.IsSplatValue(bc2, true);
			if (splatOrSplitV1 && splatOrSplitV2)
				return SplitAndLowerShuffle(loc, type, v1, v2, mask, dag, false);
		}
		// Otherwise, just fall back to decomposed shuffles and a blend/unpack. This
		// requires that the decomposed single-input shuffles don't end up here.
		return LowerShuffleAsDecomposedShuffleMerge(loc, type, v1, v2, mask, zeroable, subtarget, dag);
	}

	/// Lower as SHUFPD(VPERM2F128(V1, V2), VPERM2F128(V1, V2)).
	/// TODO: Extend to support v8f32 (+ 512-bit shuffles).
	static SDValue LowerShuffleAsLanePermuteAndSHUFP(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, SelectionDAG dag)
	{
		int32[?] lhsMask = .(-1, -1, -1, -1);
		int32[?] rhsMask = .(-1, -1, -1, -1);
		int32[?] shufpdMask = .(-1, -1, -1, -1);
		// As SHUFPD uses a single LHS/RHS element per lane, we can always
		// perform the shuffle once the lanes have been shuffled in place.
		for (int i = 0; i != 4; i++)
		{
			let m = mask[i];
			if (m < 0)
				continue;
			int laneBase = i & ~1;
			if ((i & 1) != 0)
				rhsMask[laneBase + (m & 1)] = m;
			else
				lhsMask[laneBase + (m & 1)] = m;
			shufpdMask[i] = m & 1;
		}
		let lhs = dag.GetVectorShuffle(type, loc, v1, v2, lhsMask);
		let rhs = dag.GetVectorShuffle(type, loc, v1, v2, rhsMask);
		return dag.GetNode(X86ISD.SHUFP, loc, type, lhs, rhs, GetSHUFPDImmForMask(shufpdMask, loc, dag));
	}

	/// Lower a vector shuffle crossing multiple 128-bit lanes as
	/// a lane permutation followed by a per-lane permutation.
	/// This is mainly for cases where we can have non-repeating permutes
	/// in each lane.
	/// TODO: This is very similar to lowerShuffleAsLanePermuteAndRepeatedMask,
	/// we should investigate merging them.
	static SDValue LowerShuffleAsLanePermuteAndPermute(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, SelectionDAG dag, X86Subtarget subtarget)
	{
		let numElts = type.Count;
		int numLanes = type.Bits / 128;
		int numEltsPerLane = numElts / numLanes;
		let canUseSublanes = subtarget.HasAVX2 && v2.IsUndef;
		/// Attempts to find a sublane permute with the given size
		/// that gets all elements into their target lanes.
		/// If successful, fills CrossLaneMask and InLaneMask and returns true.
		/// If unsuccessful, returns false and may overwrite InLaneMask.
		SDValue GetSublanePermute(int numSublanes)
		{
			int numSublanesPerLane = numSublanes / numLanes;
			int numEltsPerSublane = numElts / numSublanes;
			let crossLaneMask = scope List<int32>();
			let inLaneMask = scope List<int32>()..Resize(numElts, cSentinelUndef);
			// CrossLaneMask but one entry == one sublane.
			let crossLaneMaskLarge = scope List<int32>()..Resize(numSublanes, cSentinelUndef);
			var demandedCrossLane = APInt.Zero(numElts);
			for (int i = 0; i != numElts; i++)
			{
				let m = mask[i];
				if (m < 0)
					continue;
				int srcSublane = m / numEltsPerSublane;
				int dstLane = i / numEltsPerLane;
				// We only need to get the elements into the right lane, not sublane.
				// So search all sublanes that make up the destination lane.
				var found = false;
				int dstSubStart = dstLane * numSublanesPerLane;
				int dstSubEnd = dstSubStart + numSublanesPerLane;
				for (var dstSublane = dstSubStart; dstSublane < dstSubEnd; dstSublane++)
				{
					if (!IsUndefOrEqual(crossLaneMaskLarge[dstSublane], srcSublane))
						continue;
					found = true;
					crossLaneMaskLarge[dstSublane] = (.)srcSublane;
					int dstSublaneOffset = dstSublane * numEltsPerSublane;
					inLaneMask[i] = (.)(dstSublaneOffset + (m % numEltsPerSublane));
					demandedCrossLane.SetBit(inLaneMask[i]);
					break;
				}
				if (!found)
					return default;
			}
			// Fill CrossLaneMask using CrossLaneMaskLarge.
			VectorUtils.NarrowShuffleMaskElts(numEltsPerSublane, crossLaneMaskLarge, crossLaneMask);
			if (!canUseSublanes)
			{
				// If we're only shuffling a single lowest lane and the rest are identity
				// then don't bother.
				// TODO - isShuffleMaskInputInPlace could be extended to something like
				// this.
				int numIdentityLanes = 0;
				var onlyShuffleLowestLane = true;
				for (int i = 0; i != numLanes; i++)
				{
					int laneOffset = i * numEltsPerLane;
					if (IsSequentialOrUndefInRange(inLaneMask, laneOffset, numEltsPerLane, i * numEltsPerLane))
						numIdentityLanes++;
					else if (crossLaneMask[laneOffset] != 0)
						onlyShuffleLowestLane = false;
				}
				if (onlyShuffleLowestLane && (numIdentityLanes == (numLanes - 1)))
					return default;
			}
			// Simplify CrossLaneMask based on the actual demanded elements.
			if (v1.HasOneUse)
			{
				for (int i = 0; i != numElts; i++)
				{
					if (!demandedCrossLane[i])
						crossLaneMask[i] = cSentinelUndef;
				}
			}
			// Avoid returning the same shuffle operation. For example,
			// t7: v16i16 = vector_shuffle<8,9,10,11,4,5,6,7,0,1,2,3,12,13,14,15> t5,
			//                             undef:v16i16
			if (AreEqual(crossLaneMask, mask) || AreEqual(inLaneMask, mask))
				return default;
			let crossLane = dag.GetVectorShuffle(type, loc, v1, v2, crossLaneMask);
			return dag.GetVectorShuffle(type, loc, crossLane, dag.GetUndef(type), inLaneMask);
		}
		// First attempt a solution with full lanes.
		let v = GetSublanePermute(numLanes);
		if (v.IsValid)
			return v;
		// The rest of the solutions use sublanes.
		if (!canUseSublanes)
			return default;
		// Then attempt a solution with 64-bit sublanes (vpermq).
		let v = GetSublanePermute(numLanes * 2);
		if (v.IsValid)
			return v;
		// If that doesn't work and we have fast variable cross-lane shuffle,
		// attempt 32-bit sublanes (vpermd).
		if (!subtarget.HasFastVariableCrossLaneShuffle)
			return default;
		return GetSublanePermute(numLanes * 4);
	}

	/// Helper to get compute inlane shuffle mask for a complete shuffle mask.
	static void ComputeInLaneShuffleMask(Span<int32> mask, int laneSize, List<int32> inLaneMask)
	{
		let size = mask.Count;
		inLaneMask.Set(mask);
		for (int i = 0; i < size; i++)
		{
			var m = ref inLaneMask[i];
			if (m < 0)
				continue;
			if (((m % size) / laneSize) != (i / laneSize))
				m = (.)(((m % laneSize) + ((i / laneSize) * laneSize)) + size);
		}
	}

	/// Lower a vector shuffle crossing multiple 128-bit lanes by shuffling one
	/// source with a lane permutation.
	/// This lowering strategy results in four instructions in the worst case for a
	/// single-input cross lane shuffle which is lower than any other fully general
	/// cross-lane shuffle strategy I'm aware of. Special cases for each particular
	/// shuffle pattern should be handled prior to trying this lowering.
	static SDValue LowerShuffleAsLanePermuteAndShuffle(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, SelectionDAG dag, X86Subtarget subtarget)
	{
		// FIXME: This should probably be generalized for 512-bit vectors as well.
		let size = mask.Count;
		int laneSize = size / 2;
		// Fold to SHUFPD(VPERM2F128(V1, V2), VPERM2F128(V1, V2)).
		// Only do this if the elements aren't all from the lower lane,
		// otherwise we're (probably) better off doing a split.
		if ((type == MVT.v4f64) && !AllOf(mask, scope (m) => m < laneSize))
			return LowerShuffleAsLanePermuteAndSHUFP(loc, type, v1, v2, mask, dag);
		// If there are only inputs from one 128-bit lane, splitting will in fact be
		// less expensive. The flags track whether the given lane contains an element
		// that crosses to another lane.
		bool allLanes = false;
		if (!subtarget.HasAVX2)
		{
			bool[?] laneCrossing = .(false, false);
			for (int i = 0; i < size; i++)
			{
				if ((mask[i] >= 0) && (((mask[i] % size) / laneSize) != (i / laneSize)))
					laneCrossing[(mask[i] % size) / laneSize] = true;
			}
			allLanes = laneCrossing[0] && laneCrossing[1];
		}
		else
		{
			bool[?] laneUsed = .(false, false);
			for (int i = 0; i < size; i++)
			{
				if (mask[i] >= 0)
					laneUsed[(mask[i] % size) / laneSize] = true;
			}
			allLanes = laneUsed[0] && laneUsed[1];
		}
		// TODO - we could support shuffling V2 in the Flipped input.
		let inLaneMask = scope List<int32>();
		ComputeInLaneShuffleMask(mask, mask.Count / 2, inLaneMask);
		// If we're not using both lanes in each lane and the inlane mask is not
		// repeating, then we're better off splitting.
		if (!allLanes && !Is128BitLaneRepeatedShuffleMask(type, inLaneMask))
			return SplitAndLowerShuffle(loc, type, v1, v2, mask, dag, false);
		// Flip the lanes, and shuffle the results which should now be in-lane.
		let pvt = type.IsFloatingPoint ? MVT.v4f64 : MVT.v4i64;
		var flipped = dag.GetBitcast(pvt, v1);
		flipped = dag.GetVectorShuffle(pvt, loc, flipped, dag.GetUndef(pvt), int32[?](2, 3, 0, 1));
		flipped = dag.GetBitcast(type, flipped);
		return dag.GetVectorShuffle(type, loc, v1, flipped, inLaneMask);
	}

	/// Handle lowering 2-lane 128-bit shuffles.
	static SDValue LowerV2X128Shuffle(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, APInt zeroable, X86Subtarget subtarget, SelectionDAG dag)
	{
		var v1;
		var v2;
		if (v2.IsUndef)
		{
			// Attempt to match VBROADCAST*128 subvector broadcast load.
			let splatLo = IsShuffleEquivalent(mask, int32[?](0, 1, 0, 1), v1);
			let splatHi = IsShuffleEquivalent(mask, int32[?](2, 3, 2, 3), v1);
			if ((splatLo || splatHi) && !subtarget.HasAVX512 && v1.HasOneUse && X86ISelHelpers.MayFoldLoad(SDPattern.PeekThroughOneUseBitcasts(v1), subtarget))
			{
				let memVT = type.HalfCount;
				int ofs = splatLo ? 0 : EVT(memVT).StoreSize;
				let ld = (LoadSDNode)SDPattern.PeekThroughOneUseBitcasts(v1).mNode;
				let bcstLd = GetBROADCASTLOAD(X86ISD.SUBV_BROADCAST_LOAD, loc, type, memVT, ld, ofs, dag);
				if (bcstLd.IsValid)
					return bcstLd;
			}
			// With AVX2, use VPERMQ/VPERMPD for unary shuffles to allow memory folding.
			if (subtarget.HasAVX2)
				return default;
		}
		let v2IsZero = !v2.IsUndef && SDPattern.IsBuildVectorAllZeros(v2.mNode);
		let widenedMask = scope List<int32>();
		if (!CanWidenShuffleElements(mask, zeroable, v2IsZero, widenedMask))
			return default;
		let isLowZero = (zeroable.ZExtValue & 0x3) == 0x3;
		let isHighZero = (zeroable.ZExtValue & 0xc) == 0xc;
		// Try to use an insert into a zero vector.
		if ((widenedMask[0] == 0) && isHighZero)
		{
			let subVT = MVT.Vector(type.Scalar, 2);
			let loV = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, subVT, v1, dag.GetVectorIdxConstant(0, loc));
			return dag.GetNode(ISD.INSERT_SUBVECTOR, loc, type, GetZeroVector(type, subtarget, dag, loc), loV, dag.GetVectorIdxConstant(0, loc));
		}
		// TODO: If minimizing size and one of the inputs is a zero vector and the
		// the zero vector has only one use, we could use a VPERM2X128 to save the
		// instruction bytes needed to explicitly generate the zero vector.
		// Blends are faster and handle all the non-lane-crossing cases.
		let blend = LowerShuffleAsBlend(loc, type, v1, v2, mask, zeroable, subtarget, dag);
		if (blend.IsValid)
			return blend;
		// If either input operand is a zero vector, use VPERM2X128 because its mask
		// allows us to replace the zero input with an implicit zero.
		if (!isLowZero && !isHighZero)
		{
			// Check for patterns which can be matched with a single insert of a 128-bit
			// subvector.
			let onlyUsesV1 = IsShuffleEquivalent(mask, int32[?](0, 1, 0, 1), v1, v2);
			if (onlyUsesV1 || IsShuffleEquivalent(mask, int32[?](0, 1, 4, 5), v1, v2))
			{
				// With AVX1, use vperm2f128 (below) to allow load folding. Otherwise,
				// this will likely become vinsertf128 which can't fold a 256-bit memop.
				if (!(SDPattern.PeekThroughBitcasts(v1).mNode is LoadSDNode))
				{
					let subVT = MVT.Vector(type.Scalar, 2);
					let subVec = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, subVT, onlyUsesV1 ? v1 : v2, dag.GetVectorIdxConstant(0, loc));
					return dag.GetNode(ISD.INSERT_SUBVECTOR, loc, type, v1, subVec, dag.GetVectorIdxConstant(2, loc));
				}
			}
			// Try to use SHUF128 if possible.
			if (subtarget.HasVLX)
			{
				if ((widenedMask[0] < 2) && (widenedMask[1] >= 2))
				{
					int permMask = ((widenedMask[0] % 2) << 0) | ((widenedMask[1] % 2) << 1);
					return dag.GetNode(X86ISD.SHUF128, loc, type, v1, v2, dag.GetTargetConstant((uint64)permMask, loc, MVT.i8));
				}
			}
		}
		// Otherwise form a 128-bit permutation. After accounting for undefs,
		// convert the 64-bit shuffle mask selection values into 128-bit
		// selection bits by dividing the indexes by 2 and shifting into positions
		// defined by a vperm2*128 instruction's immediate control byte.
		// The immediate permute control byte looks like this:
		//    [1:0] - select 128 bits from sources for low half of destination
		//    [2]   - ignore
		//    [3]   - zero low half of destination
		//    [5:4] - select 128 bits from sources for high half of destination
		//    [6]   - ignore
		//    [7]   - zero high half of destination
		int permMask = 0;
		permMask |= isLowZero ? 0x08 : (widenedMask[0] << 0);
		permMask |= isHighZero ? 0x80 : (widenedMask[1] << 4);
		// Check the immediate mask and replace unused sources with undef.
		if (((permMask & 0x0a) != 0x00) && ((permMask & 0xa0) != 0x00))
			v1 = dag.GetUndef(type);
		if (((permMask & 0x0a) != 0x02) && ((permMask & 0xa0) != 0x20))
			v2 = dag.GetUndef(type);
		return dag.GetNode(X86ISD.VPERM2X128, loc, type, v1, v2, dag.GetTargetConstant((uint64)permMask, loc, MVT.i8));
	}

	/// Lower a vector shuffle by first fixing the 128-bit lanes and then
	/// shuffling each lane.
	/// This attempts to create a repeated lane shuffle where each lane uses one
	/// or two of the lanes of the inputs. The lanes of the input vectors are
	/// shuffled in one or two independent shuffles to get the lanes into the
	/// position needed by the final shuffle.
	static SDValue LowerShuffleAsLanePermuteAndRepeatedMask(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, X86Subtarget subtarget,
		SelectionDAG dag)
	{
		if (Is128BitLaneRepeatedShuffleMask(type, mask))
			return default;
		let numElts = mask.Count;
		int numLanes = type.Bits / 128;
		int numLaneElts = 128 / type.ScalarBits;
		let repeatMask = scope List<int32>()..Resize(numLaneElts, -1);
		let laneSrcs = scope List<int32[2]>()..Resize(numLanes, .(-1, -1));
		// First pass will try to fill in the RepeatMask from lanes that need two
		// sources.
		for (int lane = 0; lane != numLanes; lane++)
		{
			int32[?] srcs = .(-1, -1);
			let inLaneMask = scope List<int32>()..Resize(numLaneElts, -1);
			for (int i = 0; i != numLaneElts; i++)
			{
				let m = mask[(lane * numLaneElts) + i];
				if (m < 0)
					continue;
				// Determine which of the possible input lanes (NumLanes from each source)
				// this element comes from. Assign that as one of the sources for this
				// lane. We can assign up to 2 sources for this lane. If we run out
				// sources we can't do anything.
				int laneSrc = m / numLaneElts;
				int src = 0;
				if ((srcs[0] < 0) || (srcs[0] == laneSrc))
					src = 0;
				else if ((srcs[1] < 0) || (srcs[1] == laneSrc))
					src = 1;
				else
					return default;
				srcs[src] = (.)laneSrc;
				inLaneMask[i] = (.)((m % numLaneElts) + (src * numElts));
			}
			// If this lane has two sources, see if it fits with the repeat mask so far.
			if (srcs[1] < 0)
				continue;
			laneSrcs[lane][0] = srcs[0];
			laneSrcs[lane][1] = srcs[1];
			bool MatchMasks(Span<int32> m1, Span<int32> m2)
			{
				let e = m1.Count;
				for (int i = 0; i != e; i++)
				{
					if ((m1[i] >= 0) && (m2[i] >= 0) && (m1[i] != m2[i]))
						return false;
				}
				return true;
			}
			void MergeMasks(Span<int32> mask, Span<int32> mergedMask)
			{
				let e = mergedMask.Count;
				for (int i = 0; i != e; i++)
				{
					let m = mask[i];
					if (m < 0)
						continue;
					mergedMask[i] = m;
				}
			}
			if (MatchMasks(inLaneMask, repeatMask))
			{
				// Merge this lane mask into the final repeat mask.
				MergeMasks(inLaneMask, repeatMask);
				continue;
			}
			// Didn't find a match. Swap the operands and try again.
			Swap!(laneSrcs[lane][0], laneSrcs[lane][1]);
			ShuffleVectorSDNode.CommuteMask(inLaneMask);
			if (MatchMasks(inLaneMask, repeatMask))
			{
				// Merge this lane mask into the final repeat mask.
				MergeMasks(inLaneMask, repeatMask);
				continue;
			}
			// Couldn't find a match with the operands in either order.
			return default;
		}
		// Now handle any lanes with only one source.
		for (int lane = 0; lane != numLanes; lane++)
		{
			// If this lane has already been processed, skip it.
			if (laneSrcs[lane][0] >= 0)
				continue;
			for (int i = 0; i != numLaneElts; i++)
			{
				let m = mask[(lane * numLaneElts) + i];
				if (m < 0)
					continue;
				// If RepeatMask isn't defined yet we can define it ourself.
				if (repeatMask[i] < 0)
					repeatMask[i] = (.)(m % numLaneElts);
				if (repeatMask[i] < numElts)
				{
					if (repeatMask[i] != (m % numLaneElts))
						return default;
					laneSrcs[lane][0] = (.)(m / numLaneElts);
				}
				else
				{
					if (repeatMask[i] != ((m % numLaneElts) + numElts))
						return default;
					laneSrcs[lane][1] = (.)(m / numLaneElts);
				}
			}
			if ((laneSrcs[lane][0] < 0) && (laneSrcs[lane][1] < 0))
				return default;
		}
		let newMask = scope List<int32>()..Resize(numElts, -1);
		for (int lane = 0; lane != numLanes; lane++)
		{
			let src = laneSrcs[lane][0];
			for (int i = 0; i != numLaneElts; i++)
			{
				int m = -1;
				if (src >= 0)
					m = (src * numLaneElts) + i;
				newMask[(lane * numLaneElts) + i] = (.)m;
			}
		}
		var newV1 = dag.GetVectorShuffle(type, loc, v1, v2, newMask);
		// Ensure we didn't get back the shuffle we started with.
		// FIXME: This is a hack to make up for some splat handling code in
		// getVectorShuffle.
		if ((newV1.mNode is ShuffleVectorSDNode) && (AreEqual(((ShuffleVectorSDNode)newV1.mNode).Mask, mask)))
			return default;
		for (int lane = 0; lane != numLanes; lane++)
		{
			let src = laneSrcs[lane][1];
			for (int i = 0; i != numLaneElts; i++)
			{
				int m = -1;
				if (src >= 0)
					m = (src * numLaneElts) + i;
				newMask[(lane * numLaneElts) + i] = (.)m;
			}
		}
		var newV2 = dag.GetVectorShuffle(type, loc, v1, v2, newMask);
		// Ensure we didn't get back the shuffle we started with.
		// FIXME: This is a hack to make up for some splat handling code in
		// getVectorShuffle.
		if ((newV2.mNode is ShuffleVectorSDNode) && (AreEqual(((ShuffleVectorSDNode)newV2.mNode).Mask, mask)))
			return default;
		for (int i = 0; i != numElts; i++)
		{
			if (mask[i] < 0)
			{
				newMask[i] = -1;
				continue;
			}
			newMask[i] = repeatMask[i % numLaneElts];
			if (newMask[i] < 0)
				continue;
			newMask[i] += (.)((i / numLaneElts) * numLaneElts);
		}
		return dag.GetVectorShuffle(type, loc, newV1, newV2, newMask);
	}

	/// If the input shuffle mask results in a vector that is undefined in all upper
	/// or lower half elements and that mask accesses only 2 halves of the
	/// shuffle's operands, return true. A mask of half the width with mask indexes
	/// adjusted to access the extracted halves of the original shuffle operands is
	/// returned in HalfMask. HalfIdx1 and HalfIdx2 return whether the upper or
	/// lower half of each input operand is accessed.
	static bool GetHalfShuffleMask(Span<int32> mask, Span<int32> halfMask, ref int halfIdx1, ref int halfIdx2)
	{
		// Exactly one half of the result must be undef to allow narrowing.
		let undefLower = IsUndefLowerHalf(mask);
		let undefUpper = IsUndefUpperHalf(mask);
		if (undefLower == undefUpper)
			return false;
		let halfNumElts = halfMask.Count;
		int maskIndexOffset = undefLower ? halfNumElts : 0;
		halfIdx1 = -1;
		halfIdx2 = -1;
		for (int i = 0; i != halfNumElts; i++)
		{
			let m = mask[i + maskIndexOffset];
			if (m < 0)
			{
				halfMask[i] = m;
				continue;
			}
			// Determine which of the 4 half vectors this element is from.
			// i.e. 0 = Lower V1, 1 = Upper V1, 2 = Lower V2, 3 = Upper V2.
			int halfIdx = m / halfNumElts;
			// Determine the element index into its half vector source.
			int halfElt = m % halfNumElts;
			// We can shuffle with up to 2 half vectors, set the new 'half'
			// shuffle mask accordingly.
			if ((halfIdx1 < 0) || (halfIdx1 == halfIdx))
			{
				halfMask[i] = (.)halfElt;
				halfIdx1 = halfIdx;
				continue;
			}
			if ((halfIdx2 < 0) || (halfIdx2 == halfIdx))
			{
				halfMask[i] = (.)(halfElt + halfNumElts);
				halfIdx2 = halfIdx;
				continue;
			}
			// Too many half vectors referenced.
			return false;
		}
		return true;
	}

	/// Given the output values from getHalfShuffleMask(), create a half width
	/// shuffle of extracted vectors followed by an insert back to full width.
	static SDValue GetShuffleHalfVectors(SDLoc loc, SDValue v1, SDValue v2, Span<int32> halfMask, int halfIdx1, int halfIdx2, bool undefLower, SelectionDAG dag,
		bool useConcat = false)
	{
		let type = v1.SimpleType;
		let halfVT = type.HalfCount;
		let halfNumElts = halfVT.Count;
		SDValue GetHalfVector(int halfIdx)
		{
			var halfIdx;
			if (halfIdx < 0)
				return dag.GetUndef(halfVT);
			let v = (halfIdx < 2) ? v1 : v2;
			halfIdx = (halfIdx % 2) * halfNumElts;
			return dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, halfVT, v, dag.GetVectorIdxConstant((uint64)halfIdx, loc));
		}
		// ins undef, (shuf (ext V1, HalfIdx1), (ext V2, HalfIdx2), HalfMask), Offset
		let half1 = GetHalfVector(halfIdx1);
		let half2 = GetHalfVector(halfIdx2);
		let v = dag.GetVectorShuffle(halfVT, loc, half1, half2, halfMask);
		if (useConcat)
		{
			var op0 = v;
			var op1 = dag.GetUndef(halfVT);
			if (undefLower)
				Swap!(op0, op1);
			return dag.GetNode(ISD.CONCAT_VECTORS, loc, type, op0, op1);
		}
		int offset = undefLower ? halfNumElts : 0;
		return dag.GetNode(ISD.INSERT_SUBVECTOR, loc, type, dag.GetUndef(type), v, dag.GetVectorIdxConstant((uint64)offset, loc));
	}

	/// Lower shuffles where an entire half of a 256 or 512-bit vector is UNDEF.
	/// This allows for fast cases such as subvector extraction/insertion
	/// or shuffling smaller vector types which can lower more efficiently.
	static SDValue LowerShuffleWithUndefHalf(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, X86Subtarget subtarget, SelectionDAG dag)
	{
		let undefLower = IsUndefLowerHalf(mask);
		if (!undefLower && !IsUndefUpperHalf(mask))
			return default;
		// Upper half is undef and lower half is whole upper subvector.
		// e.g. vector_shuffle <4, 5, 6, 7, u, u, u, u> or <2, 3, u, u>
		let halfVT = type.HalfCount;
		let halfNumElts = halfVT.Count;
		if (!undefLower && IsSequentialOrUndefInRange(mask, 0, halfNumElts, halfNumElts))
		{
			let hi = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, halfVT, v1, dag.GetVectorIdxConstant((uint64)halfNumElts, loc));
			return dag.GetNode(ISD.INSERT_SUBVECTOR, loc, type, dag.GetUndef(type), hi, dag.GetVectorIdxConstant(0, loc));
		}
		// Lower half is undef and upper half is whole lower subvector.
		// e.g. vector_shuffle <u, u, u, u, 0, 1, 2, 3> or <u, u, 0, 1>
		if (undefLower && IsSequentialOrUndefInRange(mask, halfNumElts, halfNumElts, 0))
		{
			let hi = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, halfVT, v1, dag.GetVectorIdxConstant(0, loc));
			return dag.GetNode(ISD.INSERT_SUBVECTOR, loc, type, dag.GetUndef(type), hi, dag.GetVectorIdxConstant((uint64)halfNumElts, loc));
		}
		int halfIdx1 = 0;
		int halfIdx2 = 0;
		let halfMask = scope List<int32>()..Resize(halfNumElts);
		if (!GetHalfShuffleMask(mask, halfMask, ref halfIdx1, ref halfIdx2))
			return default;
		// Only shuffle the halves of the inputs when useful.
		int numLowerHalves = BitIf((halfIdx1 == 0) || (halfIdx1 == 2), 0) + BitIf((halfIdx2 == 0) || (halfIdx2 == 2), 0);
		int numUpperHalves = BitIf((halfIdx1 == 1) || (halfIdx1 == 3), 0) + BitIf((halfIdx2 == 1) || (halfIdx2 == 3), 0);
		// Determine the larger pattern of undef/halves, then decide if it's worth
		// splitting the shuffle based on subtarget capabilities and types.
		int eltWidth = type.Scalar.Bits;
		if (!undefLower)
		{
			// XXXXuuuu: no insert is needed.
			// Always extract lowers when setting lower - these are all free subreg ops.
			if (numUpperHalves == 0)
				return GetShuffleHalfVectors(loc, v1, v2, halfMask, halfIdx1, halfIdx2, undefLower, dag);
			if (numUpperHalves == 1)
			{
				// AVX2 has efficient 32/64-bit element cross-lane shuffles.
				if (subtarget.HasAVX2)
				{
					// extract128 + vunpckhps/vshufps, is better than vblend + vpermps.
					if ((eltWidth == 32) && (numLowerHalves != 0) && halfVT.Is128BitVector && !Is128BitUnpackShuffleMask(halfMask, dag) &&
						(!IsSingleSHUFPSMask(halfMask) || subtarget.HasFastVariableCrossLaneShuffle))
						return default;
					// If this is an unary shuffle (assume that the 2nd operand is
					// canonicalized to undef), then we can use vpermpd. Otherwise, we
					// are better off extracting the upper half of 1 operand and using a
					// narrow shuffle.
					if ((eltWidth == 64) && v2.IsUndef)
						return default;
					// If this is an unary vXi8 shuffle with inplace halves, then perform as
					// full width pshufb, and then merge.
					if ((eltWidth == 8) && (halfIdx1 == 0) && (halfIdx2 == 1))
						return default;
				}
				// AVX512 has efficient cross-lane shuffles for all legal 512-bit types.
				if (subtarget.HasAVX512 && type.Is512BitVector)
					return default;
				// Extract + narrow shuffle is better than the wide alternative.
				return GetShuffleHalfVectors(loc, v1, v2, halfMask, halfIdx1, halfIdx2, undefLower, dag);
			}
			// Don't extract both uppers, instead shuffle and then extract.
			return default;
		}
		// UndefLower - uuuuXXXX: an insert to high half is required if we split this.
		if (numUpperHalves == 0)
		{
			// AVX2 has efficient 64-bit element cross-lane shuffles.
			// TODO: Refine to account for unary shuffle, splat, and other masks?
			if (subtarget.HasAVX2 && (eltWidth == 64))
				return default;
			// AVX512 has efficient cross-lane shuffles for all legal 512-bit types.
			if (subtarget.HasAVX512 && type.Is512BitVector)
				return default;
			// Narrow shuffle + insert is better than the wide alternative.
			return GetShuffleHalfVectors(loc, v1, v2, halfMask, halfIdx1, halfIdx2, undefLower, dag);
		}
		// NumUpperHalves != 0: don't bother with extract, shuffle, and then insert.
		return default;
	}

	/// Handle case where shuffle sources are coming from the same 128-bit lane and
	/// every lane can be represented as the same repeating mask - allowing us to
	/// shuffle the sources with the repeating shuffle and then permute the result
	/// to the destination lanes.
	static SDValue LowerShuffleAsRepeatedMaskAndLanePermute(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, X86Subtarget subtarget,
		SelectionDAG dag)
	{
		let numElts = type.Count;
		int numLanes = type.Bits / 128;
		int numLaneElts = numElts / numLanes;
		// On AVX2 we may be able to just shuffle the lowest elements and then
		// broadcast the result.
		if (subtarget.HasAVX2)
		{
			for (let broadcastSize in int32[?](16, 32, 64))
			{
				if (broadcastSize <= type.ScalarBits)
					continue;
				int numBroadcastElts = broadcastSize / type.ScalarBits;
				// Attempt to match a repeating pattern every NumBroadcastElts,
				// accounting for UNDEFs but only references the lowest 128-bit
				// lane of the inputs.
				bool FindRepeatingBroadcastMask(List<int32> repeatMask)
				{
					for (int i = 0; i != numElts; i += numBroadcastElts)
					{
						for (int j = 0; j != numBroadcastElts; j++)
						{
							let m = mask[i + j];
							if (m < 0)
								continue;
							var r = ref repeatMask[j];
							if (0 != ((m % numElts) / numLaneElts))
								return false;
							if ((0 <= r) && (r != m))
								return false;
							r = m;
						}
					}
					return true;
				}
				let repeatMask = scope List<int32>()..Resize(numElts, -1);
				if (!FindRepeatingBroadcastMask(repeatMask))
					continue;
				// Shuffle the (lowest) repeated elements in place for broadcast.
				let repeatShuf = dag.GetVectorShuffle(type, loc, v1, v2, repeatMask);
				// Shuffle the actual broadcast.
				let broadcastMask = scope List<int32>()..Resize(numElts, -1);
				for (int i = 0; i != numElts; i += numBroadcastElts)
				{
					for (int j = 0; j != numBroadcastElts; j++)
						broadcastMask[i + j] = (.)j;
				}
				// Avoid returning the same shuffle operation. For example,
				// v8i32 = vector_shuffle<0,1,0,1,0,1,0,1> t5, undef:v8i32
				if (AreEqual(broadcastMask, mask))
					return default;
				return dag.GetVectorShuffle(type, loc, repeatShuf, dag.GetUndef(type), broadcastMask);
			}
		}
		// Bail if the shuffle mask doesn't cross 128-bit lanes.
		if (!Is128BitLaneCrossingShuffleMask(type, mask))
			return default;
		// Bail if we already have a repeated lane shuffle mask.
		if (Is128BitLaneRepeatedShuffleMask(type, mask))
			return default;
		// Helper to look for repeated mask in each split sublane, and that those
		// sublanes can then be permuted into place.
		SDValue ShuffleSubLanes(int subLaneScale)
		{
			int numSubLanes = numLanes * subLaneScale;
			int numSubLaneElts = numLaneElts / subLaneScale;
			// Check that all the sources are coming from the same lane and see if we
			// can form a repeating shuffle mask (local to each sub-lane). At the same
			// time, determine the source sub-lane for each destination sub-lane.
			int topSrcSubLane = -1;
			let dst2SrcSubLanes = scope List<int32>()..Resize(numSubLanes, -1);
			let repeatedSubLaneMasks = scope List<List<int32>>();
			for (int i < subLaneScale)
				repeatedSubLaneMasks.Add(scope:: List<int32>()..Resize(numSubLaneElts, cSentinelUndef));
			for (int dstSubLane = 0; dstSubLane != numSubLanes; dstSubLane++)
			{
				// Extract the sub-lane mask, check that it all comes from the same lane
				// and normalize the mask entries to come from the first lane.
				int srcLane = -1;
				let subLaneMask = scope List<int32>()..Resize(numSubLaneElts, -1);
				for (int elt = 0; elt != numSubLaneElts; elt++)
				{
					let m = mask[(dstSubLane * numSubLaneElts) + elt];
					if (m < 0)
						continue;
					int lane = (m % numElts) / numLaneElts;
					if ((0 <= srcLane) && (srcLane != lane))
						return default;
					srcLane = lane;
					int localM = (m % numLaneElts) + ((m < numElts) ? 0 : numElts);
					subLaneMask[elt] = (.)localM;
				}
				// Whole sub-lane is UNDEF.
				if (srcLane < 0)
					continue;
				// Attempt to match against the candidate repeated sub-lane masks.
				for (int subLane = 0; subLane != subLaneScale; subLane++)
				{
					bool MatchMasks(Span<int32> m1, Span<int32> m2)
					{
						for (int i = 0; i != numSubLaneElts; i++)
						{
							if ((m1[i] < 0) || (m2[i] < 0))
								continue;
							if (m1[i] != m2[i])
								return false;
						}
						return true;
					}
					let repeatedSubLaneMask = repeatedSubLaneMasks[subLane];
					if (!MatchMasks(subLaneMask, repeatedSubLaneMask))
						continue;
					// Merge the sub-lane mask into the matching repeated sub-lane mask.
					for (int i = 0; i != numSubLaneElts; i++)
					{
						let m = subLaneMask[i];
						if (m < 0)
							continue;
						repeatedSubLaneMask[i] = m;
					}
					// Track the top most source sub-lane - by setting the remaining to
					// UNDEF we can greatly simplify shuffle matching.
					int srcSubLane = (srcLane * subLaneScale) + subLane;
					topSrcSubLane = Math.Max(topSrcSubLane, srcSubLane);
					dst2SrcSubLanes[dstSubLane] = (.)srcSubLane;
					break;
				}
				// Bail if we failed to find a matching repeated sub-lane mask.
				if (dst2SrcSubLanes[dstSubLane] < 0)
					return default;
			}
			// Create a repeating shuffle mask for the entire vector.
			let repeatedMask = scope List<int32>()..Resize(numElts, -1);
			for (int subLane = 0; subLane <= topSrcSubLane; subLane++)
			{
				int lane = subLane / subLaneScale;
				let repeatedSubLaneMask = repeatedSubLaneMasks[subLane % subLaneScale];
				for (int elt = 0; elt != numSubLaneElts; elt++)
				{
					let m = repeatedSubLaneMask[elt];
					if (m < 0)
						continue;
					int idx = (subLane * numSubLaneElts) + elt;
					repeatedMask[idx] = (.)(m + (lane * numLaneElts));
				}
			}
			// Shuffle each source sub-lane to its destination.
			let subLaneMask = scope List<int32>()..Resize(numElts, -1);
			for (int i = 0; i != numElts; i += numSubLaneElts)
			{
				let srcSubLane = dst2SrcSubLanes[i / numSubLaneElts];
				if (srcSubLane < 0)
					continue;
				for (int j = 0; j != numSubLaneElts; j++)
					subLaneMask[i + j] = (.)(j + (srcSubLane * numSubLaneElts));
			}
			// Avoid returning the same shuffle operation.
			// v8i32 = vector_shuffle<0,1,4,5,2,3,6,7> t5, undef:v8i32
			if (AreEqual(repeatedMask, mask) || AreEqual(subLaneMask, mask))
				return default;
			let repeatedShuffle = dag.GetVectorShuffle(type, loc, v1, v2, repeatedMask);
			return dag.GetVectorShuffle(type, loc, repeatedShuffle, dag.GetUndef(type), subLaneMask);
		}
		// On AVX2 targets we can permute 256-bit vectors as 64-bit sub-lanes
		// (with PERMQ/PERMPD). On AVX2/AVX512BW targets, permuting 32-bit sub-lanes,
		// even with a variable shuffle, can be worth it for v32i8/v64i8 vectors.
		// Otherwise we can only permute whole 128-bit lanes.
		int minSubLaneScale = 1;
		int maxSubLaneScale = 1;
		if (subtarget.HasAVX2 && type.Is256BitVector)
		{
			let onlyLowestElts = IsUndefOrInRange(mask, 0, numLaneElts);
			minSubLaneScale = 2;
			maxSubLaneScale = (!onlyLowestElts && v2.IsUndef && (type == MVT.v32i8)) ? 4 : 2;
		}
		if (subtarget.HasBWI && (type == MVT.v64i8))
			minSubLaneScale = maxSubLaneScale = 4;
		for (var scale = minSubLaneScale; scale <= maxSubLaneScale; scale *= 2)
		{
			let shuffle = ShuffleSubLanes(scale);
			if (shuffle.IsValid)
				return shuffle;
		}
		return default;
	}

	static bool MatchShuffleWithSHUFPD(MVT type, ref SDValue v1, ref SDValue v2, ref bool forceV1Zero, ref bool forceV2Zero, ref int shuffleImm,
		Span<int32> mask, APInt zeroable)
	{
		let numElts = type.Count;
		bool[?] zeroLane = .(true, true);
		for (int i = 0; i < numElts; i++)
			zeroLane[i & 1] &= zeroable[i];
		// Mask for V8F64: 0/1,  8/9,  2/3,  10/11, 4/5, ..
		// Mask for V4F64; 0/1,  4/5,  2/3,  6/7..
		var isSHUFPD = true;
		var isCommutable = true;
		let shufpdMask = scope List<int32>()..Resize(numElts, -1);
		for (int i = 0; i < numElts; i++)
		{
			if ((mask[i] == cSentinelUndef) || zeroLane[i & 1])
				continue;
			if (mask[i] < 0)
				return false;
			int val = (i & 6) + (numElts * (i & 1));
			int commutVal = (i & 0xe) + (numElts * ((i & 1) ^ 1));
			if ((mask[i] < val) || (mask[i] > (val + 1)))
				isSHUFPD = false;
			if ((mask[i] < commutVal) || (mask[i] > (commutVal + 1)))
				isCommutable = false;
			shufpdMask[i] = mask[i] % 2;
		}
		if (!isSHUFPD && !isCommutable)
			return false;
		if (!isSHUFPD && isCommutable)
			Swap!(v1, v2);
		forceV1Zero = zeroLane[0];
		forceV2Zero = zeroLane[1];
		shuffleImm = GetSHUFPDImm(shufpdMask);
		return true;
	}

	static SDValue LowerShuffleWithSHUFPD(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, APInt zeroable, X86Subtarget subtarget, SelectionDAG dag)
	{
		var v1;
		var v2;
		int immediate = 0;
		var forceV1Zero = false;
		var forceV2Zero = false;
		if (!MatchShuffleWithSHUFPD(type, ref v1, ref v2, ref forceV1Zero, ref forceV2Zero, ref immediate, mask, zeroable))
			return default;
		// Create a REAL zero vector - ISD::isBuildVectorAllZeros allows UNDEFs.
		if (forceV1Zero)
			v1 = GetZeroVector(type, subtarget, dag, loc);
		if (forceV2Zero)
			v2 = GetZeroVector(type, subtarget, dag, loc);
		return dag.GetNode(X86ISD.SHUFP, loc, type, v1, v2, dag.GetTargetConstant((uint64)immediate, loc, MVT.i8));
	}

	/// Look for {0, 8, 16, 24, 32, 40, 48, 56 } in the first 8 elements. Followed
	/// by zeroable elements in the remaining 24 elements. Turn this into two
	/// vmovqb instructions shuffled together.
	static SDValue LowerShuffleAsVTRUNCAndUnpack(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, APInt zeroable, SelectionDAG dag)
	{
		var v1;
		var v2;
		// The first 8 indices should be every 8th element.
		if (!IsSequentialOrUndefInRange(mask, 0, 8, 0, 8))
			return default;
		// Remaining elements need to be zeroable.
		if (zeroable.CountLeadingOnes() < (mask.Count - 8))
			return default;
		v1 = dag.GetBitcast(MVT.v4i64, v1);
		v2 = dag.GetBitcast(MVT.v4i64, v2);
		v1 = dag.GetNode(X86ISD.VTRUNC, loc, MVT.v16i8, v1);
		v2 = dag.GetNode(X86ISD.VTRUNC, loc, MVT.v16i8, v2);
		// The VTRUNCs will put 0s in the upper 12 bytes. Use them to put zeroes in
		// the upper bits of the result using an unpckldq.
		let unpack = dag.GetVectorShuffle(MVT.v16i8, loc, v1, v2, int32[?](0, 1, 2, 3, 16, 17, 18, 19, 4, 5, 6, 7, 20, 21, 22, 23));
		// Insert the unpckldq into a zero vector to widen to v32i8.
		return dag.GetNode(ISD.INSERT_SUBVECTOR, loc, MVT.v32i8, dag.GetConstant(0, loc, MVT.v32i8), unpack, dag.GetVectorIdxConstant(0, loc));
	}

	/// a = shuffle v1, v2, mask1    ; interleaving lower lanes of v1 and v2
	/// b = shuffle v1, v2, mask2    ; interleaving higher lanes of v1 and v2
	///     =>
	/// ul = unpckl v1, v2
	/// uh = unpckh v1, v2
	/// a = vperm ul, uh
	/// b = vperm ul, uh
	/// Pattern-match interleave(256b v1, 256b v2) -> 512b v3 and lower it into unpck
	/// and permute. We cannot directly match v3 because it is split into two
	/// 256-bit vectors in earlier isel stages. Therefore, this function matches a
	/// pair of 256-bit shuffles and makes sure the masks are consecutive.
	/// Once unpck and permute nodes are created, the permute corresponding to this
	/// shuffle is returned, while the other permute replaces the other half of the
	/// shuffle in the selection dag.
	static SDValue LowerShufflePairAsUNPCKAndPermute(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, SelectionDAG dag)
	{
		if ((type != MVT.v8f32) && (type != MVT.v8i32) && (type != MVT.v16i16) && (type != MVT.v32i8))
			return default;
		// <B0, B1, B0+1, B1+1, ..., >
		bool IsInterleavingPattern(Span<int32> mask, int begin0, int begin1)
		{
			let size = mask.Count;
			for (int i = 0; i < size; i += 2)
			{
				if ((mask[i] != (begin0 + (i / 2))) || (mask[i + 1] != (begin1 + (i / 2))))
					return false;
			}
			return true;
		}
		// Check which half is this shuffle node
		let numElts = type.Count;
		int firstQtr = numElts / 2;
		int thirdQtr = numElts + (numElts / 2);
		let isFirstHalf = IsInterleavingPattern(mask, 0, numElts);
		let isSecondHalf = IsInterleavingPattern(mask, firstQtr, thirdQtr);
		if (!isFirstHalf && !isSecondHalf)
			return default;
		// Find the intersection between shuffle users of V1 and V2.
		let shuffles = scope List<SDNode>();
		for (let user in v1.mNode.Users)
		{
			if ((user.mOpcode == ISD.VECTOR_SHUFFLE) && (user[0] == v1) && (user[1] == v2))
				shuffles.Add(user);
		}
		// Limit user size to two for now.
		if (shuffles.Count != 2)
			return default;
		// Find out which half of the 512-bit shuffles is each smaller shuffle
		let svn1 = (ShuffleVectorSDNode)shuffles[0];
		let svn2 = (ShuffleVectorSDNode)shuffles[1];
		SDNode firstHalf = null;
		SDNode secondHalf = null;
		if (IsInterleavingPattern(svn1.Mask, 0, numElts) && IsInterleavingPattern(svn2.Mask, firstQtr, thirdQtr))
		{
			firstHalf = shuffles[0];
			secondHalf = shuffles[1];
		}
		else if (IsInterleavingPattern(svn1.Mask, firstQtr, thirdQtr) && IsInterleavingPattern(svn2.Mask, 0, numElts))
		{
			firstHalf = shuffles[1];
			secondHalf = shuffles[0];
		}
		else
			return default;
		// Lower into unpck and perm. Return the perm of this shuffle and replace
		// the other.
		let unpckl = dag.GetNode(X86ISD.UNPCKL, loc, type, v1, v2);
		let unpckh = dag.GetNode(X86ISD.UNPCKH, loc, type, v1, v2);
		var perm1 = dag.GetNode(X86ISD.VPERM2X128, loc, type, unpckl, unpckh, dag.GetTargetConstant(0x20, loc, MVT.i8));
		var perm2 = dag.GetNode(X86ISD.VPERM2X128, loc, type, unpckl, unpckh, dag.GetTargetConstant(0x31, loc, MVT.i8));
		if (isFirstHalf)
		{
			dag.ReplaceAllUsesWith(secondHalf, Span<SDValue>(&perm2, 1));
			return perm1;
		}
		dag.ReplaceAllUsesWith(firstHalf, Span<SDValue>(&perm1, 1));
		return perm2;
	}
}
