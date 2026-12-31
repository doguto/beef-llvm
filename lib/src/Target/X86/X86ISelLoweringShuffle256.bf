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
	/// Handle lowering of 4-lane 64-bit floating point shuffles.
	/// Also ends up handling lowering of 4-lane 64-bit integer shuffles when AVX2
	/// isn't available.
	static SDValue LowerV4F64Shuffle(SDLoc loc, Span<int32> mask, APInt zeroable, SDValue v1, SDValue v2, X86Subtarget subtarget, SelectionDAG dag)
	{
		let v = LowerV2X128Shuffle(loc, MVT.v4f64, v1, v2, mask, zeroable, subtarget, dag);
		if (v.IsValid)
			return v;
		if (v2.IsUndef)
		{
			// Check for being able to broadcast a single element.
			let broadcast = LowerShuffleAsBroadcast(loc, MVT.v4f64, v1, v2, mask, subtarget, dag);
			if (broadcast.IsValid)
				return broadcast;
			// Use low duplicate instructions for masks that match their pattern.
			if (IsShuffleEquivalent(mask, int32[?](0, 0, 2, 2), v1, v2))
				return dag.GetNode(X86ISD.MOVDDUP, loc, MVT.v4f64, v1);
			if (!Is128BitLaneCrossingShuffleMask(MVT.v4f64, mask))
			{
				// Non-half-crossing single input shuffles can be lowered with an
				// interleaved permutation.
				int vpermilpMask = BitIf(mask[0] == 1, 0) | BitIf(mask[1] == 1, 1) | BitIf(mask[2] == 3, 2) | BitIf(mask[3] == 3, 3);
				return dag.GetNode(X86ISD.VPERMILPI, loc, MVT.v4f64, v1, dag.GetTargetConstant((uint64)vpermilpMask, loc, MVT.i8));
			}
			// With AVX2 we have direct support for this permutation.
			if (subtarget.HasAVX2)
				return dag.GetNode(X86ISD.VPERMI, loc, MVT.v4f64, v1, GetV4X86ShuffleImm8ForMask(mask, loc, dag));
			// Try to create an in-lane repeating shuffle mask and then shuffle the
			// results into the target lanes.
			let v = LowerShuffleAsRepeatedMaskAndLanePermute(loc, MVT.v4f64, v1, v2, mask, subtarget, dag);
			if (v.IsValid)
				return v;
			// Try to permute the lanes and then use a per-lane permute.
			let v = LowerShuffleAsLanePermuteAndPermute(loc, MVT.v4f64, v1, v2, mask, dag, subtarget);
			if (v.IsValid)
				return v;
			// Otherwise, fall back.
			return LowerShuffleAsLanePermuteAndShuffle(loc, MVT.v4f64, v1, v2, mask, dag, subtarget);
		}
		let blend = LowerShuffleAsBlend(loc, MVT.v4f64, v1, v2, mask, zeroable, subtarget, dag);
		if (blend.IsValid)
			return blend;
		// Use dedicated unpack instructions for masks that match their pattern.
		let v = LowerShuffleWithUNPCK(loc, MVT.v4f64, v1, v2, mask, dag);
		if (v.IsValid)
			return v;
		let op = LowerShuffleWithSHUFPD(loc, MVT.v4f64, v1, v2, mask, zeroable, subtarget, dag);
		if (op.IsValid)
			return op;
		let v1IsInPlace = IsShuffleMaskInputInPlace(0, mask);
		let v2IsInPlace = IsShuffleMaskInputInPlace(1, mask);
		let v1IsSplat = IsShuffleMaskInputBroadcastable(0, mask);
		let v2IsSplat = IsShuffleMaskInputBroadcastable(1, mask);
		// If we have lane crossing shuffles AND they don't all come from the lower
		// lane elements, lower to SHUFPD(VPERM2F128(V1, V2), VPERM2F128(V1, V2)).
		// TODO: Handle BUILD_VECTOR sources which getVectorShuffle currently
		// canonicalize to a blend of splat which isn't necessary for this combine.
		if (Is128BitLaneCrossingShuffleMask(MVT.v4f64, mask) && !AllOf(mask, scope (m) => (m < 2) || ((4 <= m) && (m < 6))) &&
			(v1.Opcode != ISD.BUILD_VECTOR) && (v2.Opcode != ISD.BUILD_VECTOR) && (!subtarget.HasAVX2 || !((v1IsInPlace || v1IsSplat) &&
			(v2IsInPlace || v2IsSplat))))
			return LowerShuffleAsLanePermuteAndSHUFP(loc, MVT.v4f64, v1, v2, mask, dag);
		// If we have one input in place, then we can permute the other input and
		// blend the result.
		if (v1IsInPlace || v2IsInPlace)
			return LowerShuffleAsDecomposedShuffleMerge(loc, MVT.v4f64, v1, v2, mask, zeroable, subtarget, dag);
		// Try to create an in-lane repeating shuffle mask and then shuffle the
		// results into the target lanes.
		let v = LowerShuffleAsRepeatedMaskAndLanePermute(loc, MVT.v4f64, v1, v2, mask, subtarget, dag);
		if (v.IsValid)
			return v;
		// Try to simplify this by merging 128-bit lanes to enable a lane-based
		// shuffle. However, if we have AVX2 and either inputs are already in place,
		// we will be able to shuffle even across lanes the other input in a single
		// instruction so skip this pattern.
		if (!(subtarget.HasAVX2 && (v1IsInPlace || v2IsInPlace)))
		{
			let v = LowerShuffleAsLanePermuteAndRepeatedMask(loc, MVT.v4f64, v1, v2, mask, subtarget, dag);
			if (v.IsValid)
				return v;
		}
		// If we have VLX support, we can use VEXPAND.
		if (subtarget.HasVLX)
		{
			let v = LowerShuffleWithEXPAND(loc, MVT.v4f64, v1, v2, mask, zeroable, subtarget, dag);
			if (v.IsValid)
				return v;
		}
		// If we have AVX2 then we always want to lower with a blend because an v4 we
		// can fully permute the elements.
		if (subtarget.HasAVX2)
			return LowerShuffleAsDecomposedShuffleMerge(loc, MVT.v4f64, v1, v2, mask, zeroable, subtarget, dag);
		// Otherwise fall back on generic lowering.
		return LowerShuffleAsSplitOrBlend(loc, MVT.v4f64, v1, v2, mask, zeroable, subtarget, dag);
	}

	/// Handle lowering of 4-lane 64-bit integer shuffles.
	/// This routine is only called when we have AVX2 and thus a reasonable
	/// instruction set for v4i64 shuffling..
	static SDValue LowerV4I64Shuffle(SDLoc loc, Span<int32> mask, APInt zeroable, SDValue v1, SDValue v2, X86Subtarget subtarget, SelectionDAG dag)
	{
		let v = LowerV2X128Shuffle(loc, MVT.v4i64, v1, v2, mask, zeroable, subtarget, dag);
		if (v.IsValid)
			return v;
		let blend = LowerShuffleAsBlend(loc, MVT.v4i64, v1, v2, mask, zeroable, subtarget, dag);
		if (blend.IsValid)
			return blend;
		// Check for being able to broadcast a single element.
		let broadcast = LowerShuffleAsBroadcast(loc, MVT.v4i64, v1, v2, mask, subtarget, dag);
		if (broadcast.IsValid)
			return broadcast;
		// Try to use shift instructions if fast.
		if (subtarget.PreferLowerShuffleAsShift)
		{
			let shift = LowerShuffleAsShift(loc, MVT.v4i64, v1, v2, mask, zeroable, subtarget, dag, true);
			if (shift.IsValid)
				return shift;
		}
		if (v2.IsUndef)
		{
			// When the shuffle is mirrored between the 128-bit lanes of the unit, we
			// can use lower latency instructions that will operate on both lanes.
			let repeatedMask = scope List<int32>();
			if (Is128BitLaneRepeatedShuffleMask(MVT.v4i64, mask, repeatedMask))
			{
				let pshufdMask = scope List<int32>();
				VectorUtils.NarrowShuffleMaskElts(2, repeatedMask, pshufdMask);
				return dag.GetBitcast(MVT.v4i64, dag.GetNode(X86ISD.PSHUFD, loc, MVT.v8i32, dag.GetBitcast(MVT.v8i32, v1), GetV4X86ShuffleImm8ForMask(pshufdMask, loc,
					dag)));
			}
			// AVX2 provides a direct instruction for permuting a single input across
			// lanes.
			return dag.GetNode(X86ISD.VPERMI, loc, MVT.v4i64, v1, GetV4X86ShuffleImm8ForMask(mask, loc, dag));
		}
		// Try to use shift instructions.
		let shift = LowerShuffleAsShift(loc, MVT.v4i64, v1, v2, mask, zeroable, subtarget, dag, false);
		if (shift.IsValid)
			return shift;
		// If we have VLX support, we can use VALIGN or VEXPAND.
		if (subtarget.HasVLX)
		{
			let rotate = LowerShuffleAsVALIGN(loc, MVT.v4i64, v1, v2, mask, zeroable, subtarget, dag);
			if (rotate.IsValid)
				return rotate;
			let v = LowerShuffleWithEXPAND(loc, MVT.v4i64, v1, v2, mask, zeroable, subtarget, dag);
			if (v.IsValid)
				return v;
		}
		// Try to use PALIGNR.
		let rotate = LowerShuffleAsByteRotate(loc, MVT.v4i64, v1, v2, mask, subtarget, dag);
		if (rotate.IsValid)
			return rotate;
		// Use dedicated unpack instructions for masks that match their pattern.
		let v = LowerShuffleWithUNPCK(loc, MVT.v4i64, v1, v2, mask, dag);
		if (v.IsValid)
			return v;
		let v1IsInPlace = IsShuffleMaskInputInPlace(0, mask);
		let v2IsInPlace = IsShuffleMaskInputInPlace(1, mask);
		// If we have one input in place, then we can permute the other input and
		// blend the result.
		if (v1IsInPlace || v2IsInPlace)
			return LowerShuffleAsDecomposedShuffleMerge(loc, MVT.v4i64, v1, v2, mask, zeroable, subtarget, dag);
		// Try to create an in-lane repeating shuffle mask and then shuffle the
		// results into the target lanes.
		let v = LowerShuffleAsRepeatedMaskAndLanePermute(loc, MVT.v4i64, v1, v2, mask, subtarget, dag);
		if (v.IsValid)
			return v;
		// Try to lower to PERMQ(BLENDD(V1,V2)).
		let v = LowerShuffleAsBlendAndPermute(loc, MVT.v4i64, v1, v2, mask, dag);
		if (v.IsValid)
			return v;
		// Try to simplify this by merging 128-bit lanes to enable a lane-based
		// shuffle. However, if we have AVX2 and either inputs are already in place,
		// we will be able to shuffle even across lanes the other input in a single
		// instruction so skip this pattern.
		if (!v1IsInPlace && !v2IsInPlace)
		{
			let result = LowerShuffleAsLanePermuteAndRepeatedMask(loc, MVT.v4i64, v1, v2, mask, subtarget, dag);
			if (result.IsValid)
				return result;
		}
		// Otherwise fall back on generic blend lowering.
		return LowerShuffleAsDecomposedShuffleMerge(loc, MVT.v4i64, v1, v2, mask, zeroable, subtarget, dag);
	}

	/// Handle lowering of 8-lane 32-bit floating point shuffles.
	/// Also ends up handling lowering of 8-lane 32-bit integer shuffles when AVX2
	/// isn't available.
	static SDValue LowerV8F32Shuffle(SDLoc loc, Span<int32> mask, APInt zeroable, SDValue v1, SDValue v2, X86Subtarget subtarget, SelectionDAG dag)
	{
		let blend = LowerShuffleAsBlend(loc, MVT.v8f32, v1, v2, mask, zeroable, subtarget, dag);
		if (blend.IsValid)
			return blend;
		// Check for being able to broadcast a single element.
		let broadcast = LowerShuffleAsBroadcast(loc, MVT.v8f32, v1, v2, mask, subtarget, dag);
		if (broadcast.IsValid)
			return broadcast;
		if (!subtarget.HasAVX2)
		{
			let inLaneMask = scope List<int32>();
			ComputeInLaneShuffleMask(mask, mask.Count / 2, inLaneMask);
			if (!Is128BitLaneRepeatedShuffleMask(MVT.v8f32, inLaneMask))
			{
				let r = SplitAndLowerShuffle(loc, MVT.v8f32, v1, v2, mask, dag, true);
				if (r.IsValid)
					return r;
			}
		}
		let zExt = LowerShuffleAsZeroOrAnyExtend(loc, MVT.v8i32, v1, v2, mask, zeroable, subtarget, dag);
		if (zExt.IsValid)
			return dag.GetBitcast(MVT.v8f32, zExt);
		// If the shuffle mask is repeated in each 128-bit lane, we have many more
		// options to efficiently lower the shuffle.
		let repeatedMask = scope List<int32>();
		if (Is128BitLaneRepeatedShuffleMask(MVT.v8f32, mask, repeatedMask))
		{
			// Use even/odd duplicate instructions for masks that match their pattern.
			if (IsShuffleEquivalent(repeatedMask, int32[?](0, 0, 2, 2), v1, v2))
				return dag.GetNode(X86ISD.MOVSLDUP, loc, MVT.v8f32, v1);
			if (IsShuffleEquivalent(repeatedMask, int32[?](1, 1, 3, 3), v1, v2))
				return dag.GetNode(X86ISD.MOVSHDUP, loc, MVT.v8f32, v1);
			if (v2.IsUndef)
				return dag.GetNode(X86ISD.VPERMILPI, loc, MVT.v8f32, v1, GetV4X86ShuffleImm8ForMask(repeatedMask, loc, dag));
			// Use dedicated unpack instructions for masks that match their pattern.
			let v = LowerShuffleWithUNPCK(loc, MVT.v8f32, v1, v2, mask, dag);
			if (v.IsValid)
				return v;
			// Otherwise, fall back to a SHUFPS sequence. Here it is important that we
			// have already handled any direct blends.
			return LowerShuffleWithSHUFPS(loc, MVT.v8f32, repeatedMask, v1, v2, dag);
		}
		// Try to create an in-lane repeating shuffle mask and then shuffle the
		// results into the target lanes.
		let v = LowerShuffleAsRepeatedMaskAndLanePermute(loc, MVT.v8f32, v1, v2, mask, subtarget, dag);
		if (v.IsValid)
			return v;
		// If we have a single input shuffle with different shuffle patterns in the
		// two 128-bit lanes use the variable mask to VPERMILPS.
		if (v2.IsUndef)
		{
			if (!Is128BitLaneCrossingShuffleMask(MVT.v8f32, mask))
			{
				let vPermMask = GetConstVector(mask, MVT.v8i32, dag, loc, true);
				return dag.GetNode(X86ISD.VPERMILPV, loc, MVT.v8f32, v1, vPermMask);
			}
			if (subtarget.HasAVX2)
			{
				let vPermMask = GetConstVector(mask, MVT.v8i32, dag, loc, true);
				return dag.GetNode(X86ISD.VPERMV, loc, MVT.v8f32, vPermMask, v1);
			}
			// Otherwise, fall back.
			return LowerShuffleAsLanePermuteAndShuffle(loc, MVT.v8f32, v1, v2, mask, dag, subtarget);
		}
		// Try to simplify this by merging 128-bit lanes to enable a lane-based
		// shuffle.
		let result = LowerShuffleAsLanePermuteAndRepeatedMask(loc, MVT.v8f32, v1, v2, mask, subtarget, dag);
		if (result.IsValid)
			return result;
		// If we have VLX support, we can use VEXPAND.
		if (subtarget.HasVLX)
		{
			let v = LowerShuffleWithEXPAND(loc, MVT.v8f32, v1, v2, mask, zeroable, subtarget, dag);
			if (v.IsValid)
				return v;
		}
		// Try to match an interleave of two v8f32s and lower them as unpck and
		// permutes using ymms. This needs to go before we try to split the vectors.
		// Don't attempt on AVX1 if we're likely to split vectors anyway.
		if ((subtarget.HasAVX2 || !(IsFreeToSplitVector(SDPattern.PeekThroughBitcasts(v1), dag) ||
			IsFreeToSplitVector(SDPattern.PeekThroughBitcasts(v2), dag))) && !subtarget.HasAVX512)
		{
			let v = LowerShufflePairAsUNPCKAndPermute(loc, MVT.v8f32, v1, v2, mask, dag);
			if (v.IsValid)
				return v;
		}
		// For non-AVX512 if the Mask is of 16bit elements in lane then try to split
		// since after split we get a more efficient code using vpunpcklwd and
		// vpunpckhwd instrs than vblend.
		if (!subtarget.HasAVX512 && IsUnpackWdShuffleMask(mask, MVT.v8f32, dag))
			return LowerShuffleAsSplitOrBlend(loc, MVT.v8f32, v1, v2, mask, zeroable, subtarget, dag);
		// If we have AVX2 then we always want to lower with a blend because at v8 we
		// can fully permute the elements.
		if (subtarget.HasAVX2)
			return LowerShuffleAsDecomposedShuffleMerge(loc, MVT.v8f32, v1, v2, mask, zeroable, subtarget, dag);
		// Otherwise fall back on generic lowering.
		return LowerShuffleAsSplitOrBlend(loc, MVT.v8f32, v1, v2, mask, zeroable, subtarget, dag);
	}

	/// Handle lowering of 8-lane 32-bit integer shuffles.
	/// This routine is only called when we have AVX2 and thus a reasonable
	/// instruction set for v8i32 shuffling..
	static SDValue LowerV8I32Shuffle(SDLoc loc, Span<int32> mask, APInt zeroable, SDValue v1, SDValue v2, X86Subtarget subtarget, SelectionDAG dag)
	{
		int numV2Elements = CountIf(mask, scope (m) => m >= 8);
		// Whenever we can lower this as a zext, that instruction is strictly faster
		// than any alternative. It also allows us to fold memory operands into the
		// shuffle in many cases.
		let zExt = LowerShuffleAsZeroOrAnyExtend(loc, MVT.v8i32, v1, v2, mask, zeroable, subtarget, dag);
		if (zExt.IsValid)
			return zExt;
		// Try to match an interleave of two v8i32s and lower them as unpck and
		// permutes using ymms. This needs to go before we try to split the vectors.
		if (!subtarget.HasAVX512)
		{
			let v = LowerShufflePairAsUNPCKAndPermute(loc, MVT.v8i32, v1, v2, mask, dag);
			if (v.IsValid)
				return v;
		}
		// For non-AVX512 if the Mask is of 16bit elements in lane then try to split
		// since after split we get a more efficient code than vblend by using
		// vpunpcklwd and vpunpckhwd instrs.
		if (IsUnpackWdShuffleMask(mask, MVT.v8i32, dag) && !v2.IsUndef && !subtarget.HasAVX512)
			return LowerShuffleAsSplitOrBlend(loc, MVT.v8i32, v1, v2, mask, zeroable, subtarget, dag);
		let blend = LowerShuffleAsBlend(loc, MVT.v8i32, v1, v2, mask, zeroable, subtarget, dag);
		if (blend.IsValid)
			return blend;
		// Check for being able to broadcast a single element.
		let broadcast = LowerShuffleAsBroadcast(loc, MVT.v8i32, v1, v2, mask, subtarget, dag);
		if (broadcast.IsValid)
			return broadcast;
		// Try to use shift instructions if fast.
		if (subtarget.PreferLowerShuffleAsShift)
		{
			let shift = LowerShuffleAsShift(loc, MVT.v8i32, v1, v2, mask, zeroable, subtarget, dag, true);
			if (shift.IsValid)
				return shift;
			if (numV2Elements == 0)
			{
				let rotate = LowerShuffleAsBitRotate(loc, MVT.v8i32, v1, mask, subtarget, dag);
				if (rotate.IsValid)
					return rotate;
			}
		}
		// If the shuffle mask is repeated in each 128-bit lane we can use more
		// efficient instructions that mirror the shuffles across the two 128-bit
		// lanes.
		let repeatedMask = scope List<int32>();
		let is128BitLaneRepeatedShuffle = Is128BitLaneRepeatedShuffleMask(MVT.v8i32, mask, repeatedMask);
		if (is128BitLaneRepeatedShuffle)
		{
			if (v2.IsUndef)
				return dag.GetNode(X86ISD.PSHUFD, loc, MVT.v8i32, v1, GetV4X86ShuffleImm8ForMask(repeatedMask, loc, dag));
			// Use dedicated unpack instructions for masks that match their pattern.
			let v = LowerShuffleWithUNPCK(loc, MVT.v8i32, v1, v2, mask, dag);
			if (v.IsValid)
				return v;
		}
		// Try to use shift instructions.
		let shift = LowerShuffleAsShift(loc, MVT.v8i32, v1, v2, mask, zeroable, subtarget, dag, false);
		if (shift.IsValid)
			return shift;
		if (!subtarget.PreferLowerShuffleAsShift && (numV2Elements == 0))
		{
			let rotate = LowerShuffleAsBitRotate(loc, MVT.v8i32, v1, mask, subtarget, dag);
			if (rotate.IsValid)
				return rotate;
		}
		// If we have VLX support, we can use VALIGN or EXPAND.
		if (subtarget.HasVLX)
		{
			let rotate = LowerShuffleAsVALIGN(loc, MVT.v8i32, v1, v2, mask, zeroable, subtarget, dag);
			if (rotate.IsValid)
				return rotate;
			let v = LowerShuffleWithEXPAND(loc, MVT.v8i32, v1, v2, mask, zeroable, subtarget, dag);
			if (v.IsValid)
				return v;
		}
		// Try to use byte rotation instructions.
		let rotate = LowerShuffleAsByteRotate(loc, MVT.v8i32, v1, v2, mask, subtarget, dag);
		if (rotate.IsValid)
			return rotate;
		// Try to create an in-lane repeating shuffle mask and then shuffle the
		// results into the target lanes.
		let v = LowerShuffleAsRepeatedMaskAndLanePermute(loc, MVT.v8i32, v1, v2, mask, subtarget, dag);
		if (v.IsValid)
			return v;
		if (v2.IsUndef)
		{
			// Try to produce a fixed cross-128-bit lane permute followed by unpack
			// because that should be faster than the variable permute alternatives.
			let v = LowerShuffleWithUNPCK256(loc, MVT.v8i32, v1, v2, mask, dag);
			if (v.IsValid)
				return v;
			// If the shuffle patterns aren't repeated but it's a single input, directly
			// generate a cross-lane VPERMD instruction.
			let vPermMask = GetConstVector(mask, MVT.v8i32, dag, loc, true);
			return dag.GetNode(X86ISD.VPERMV, loc, MVT.v8i32, vPermMask, v1);
		}
		// Assume that a single SHUFPS is faster than an alternative sequence of
		// multiple instructions (even if the CPU has a domain penalty).
		// If some CPU is harmed by the domain switch, we can fix it in a later pass.
		if (is128BitLaneRepeatedShuffle && IsSingleSHUFPSMask(repeatedMask))
		{
			let castV1 = dag.GetBitcast(MVT.v8f32, v1);
			let castV2 = dag.GetBitcast(MVT.v8f32, v2);
			let shufPS = LowerShuffleWithSHUFPS(loc, MVT.v8f32, repeatedMask, castV1, castV2, dag);
			return dag.GetBitcast(MVT.v8i32, shufPS);
		}
		// Try to simplify this by merging 128-bit lanes to enable a lane-based
		// shuffle.
		let result = LowerShuffleAsLanePermuteAndRepeatedMask(loc, MVT.v8i32, v1, v2, mask, subtarget, dag);
		if (result.IsValid)
			return result;
		// Otherwise fall back on generic blend lowering.
		return LowerShuffleAsDecomposedShuffleMerge(loc, MVT.v8i32, v1, v2, mask, zeroable, subtarget, dag);
	}

	/// Handle lowering of 16-lane 16-bit integer shuffles.
	/// This routine is only called when we have AVX2 and thus a reasonable
	/// instruction set for v16i16 shuffling..
	static SDValue LowerV16I16Shuffle(SDLoc loc, Span<int32> mask, APInt zeroable, SDValue v1, SDValue v2, X86Subtarget subtarget, SelectionDAG dag)
	{
		// Whenever we can lower this as a zext, that instruction is strictly faster
		// than any alternative. It also allows us to fold memory operands into the
		// shuffle in many cases.
		let zExt = LowerShuffleAsZeroOrAnyExtend(loc, MVT.v16i16, v1, v2, mask, zeroable, subtarget, dag);
		if (zExt.IsValid)
			return zExt;
		// Check for being able to broadcast a single element.
		let broadcast = LowerShuffleAsBroadcast(loc, MVT.v16i16, v1, v2, mask, subtarget, dag);
		if (broadcast.IsValid)
			return broadcast;
		let blend = LowerShuffleAsBlend(loc, MVT.v16i16, v1, v2, mask, zeroable, subtarget, dag);
		if (blend.IsValid)
			return blend;
		// Use dedicated unpack instructions for masks that match their pattern.
		let v = LowerShuffleWithUNPCK(loc, MVT.v16i16, v1, v2, mask, dag);
		if (v.IsValid)
			return v;
		// Use dedicated pack instructions for masks that match their pattern.
		let v = LowerShuffleWithPACK(loc, MVT.v16i16, v1, v2, mask, subtarget, dag);
		if (v.IsValid)
			return v;
		// Try to use lower using a truncation.
		let v = LowerShuffleAsVTRUNC(loc, MVT.v16i16, v1, v2, mask, zeroable, subtarget, dag);
		if (v.IsValid)
			return v;
		// Try to use shift instructions.
		let shift = LowerShuffleAsShift(loc, MVT.v16i16, v1, v2, mask, zeroable, subtarget, dag, false);
		if (shift.IsValid)
			return shift;
		// Try to use byte rotation instructions.
		let rotate = LowerShuffleAsByteRotate(loc, MVT.v16i16, v1, v2, mask, subtarget, dag);
		if (rotate.IsValid)
			return rotate;
		// Try to create an in-lane repeating shuffle mask and then shuffle the
		// results into the target lanes.
		let v = LowerShuffleAsRepeatedMaskAndLanePermute(loc, MVT.v16i16, v1, v2, mask, subtarget, dag);
		if (v.IsValid)
			return v;
		if (v2.IsUndef)
		{
			// Try to use bit rotation instructions.
			let rotate = LowerShuffleAsBitRotate(loc, MVT.v16i16, v1, mask, subtarget, dag);
			if (rotate.IsValid)
				return rotate;
			// Try to produce a fixed cross-128-bit lane permute followed by unpack
			// because that should be faster than the variable permute alternatives.
			let v = LowerShuffleWithUNPCK256(loc, MVT.v16i16, v1, v2, mask, dag);
			if (v.IsValid)
				return v;
			// There are no generalized cross-lane shuffle operations available on i16
			// element types.
			if (Is128BitLaneCrossingShuffleMask(MVT.v16i16, mask))
			{
				let v = LowerShuffleAsLanePermuteAndPermute(loc, MVT.v16i16, v1, v2, mask, dag, subtarget);
				if (v.IsValid)
					return v;
				return LowerShuffleAsLanePermuteAndShuffle(loc, MVT.v16i16, v1, v2, mask, dag, subtarget);
			}
			let repeatedMask = scope List<int32>();
			if (Is128BitLaneRepeatedShuffleMask(MVT.v16i16, mask, repeatedMask))
			{
				// As this is a single-input shuffle, the repeated mask should be
				// a strictly valid v8i16 mask that we can pass through to the v8i16
				// lowering to handle even the v16 case.
				return LowerV8I16GeneralSingleInputShuffle(loc, MVT.v16i16, v1, repeatedMask, subtarget, dag);
			}
		}
		let pshufb = LowerShuffleWithPSHUFB(loc, MVT.v16i16, mask, v1, v2, zeroable, subtarget, dag);
		if (pshufb.IsValid)
			return pshufb;
		// AVX512BW can lower to VPERMW (non-VLX will pad to v32i16).
		if (subtarget.HasBWI)
			return LowerShuffleWithPERMV(loc, MVT.v16i16, mask, v1, v2, subtarget, dag);
		// Try to simplify this by merging 128-bit lanes to enable a lane-based
		// shuffle.
		let result = LowerShuffleAsLanePermuteAndRepeatedMask(loc, MVT.v16i16, v1, v2, mask, subtarget, dag);
		if (result.IsValid)
			return result;
		// Try to permute the lanes and then use a per-lane permute.
		let v = LowerShuffleAsLanePermuteAndPermute(loc, MVT.v16i16, v1, v2, mask, dag, subtarget);
		if (v.IsValid)
			return v;
		// Try to match an interleave of two v16i16s and lower them as unpck and
		// permutes using ymms.
		if (!subtarget.HasAVX512)
		{
			let v = LowerShufflePairAsUNPCKAndPermute(loc, MVT.v16i16, v1, v2, mask, dag);
			if (v.IsValid)
				return v;
		}
		// Otherwise fall back on generic lowering.
		return LowerShuffleAsSplitOrBlend(loc, MVT.v16i16, v1, v2, mask, zeroable, subtarget, dag);
	}

	/// Handle lowering of 32-lane 8-bit integer shuffles.
	/// This routine is only called when we have AVX2 and thus a reasonable
	/// instruction set for v32i8 shuffling..
	static SDValue LowerV32I8Shuffle(SDLoc loc, Span<int32> mask, APInt zeroable, SDValue v1, SDValue v2, X86Subtarget subtarget, SelectionDAG dag)
	{
		// Whenever we can lower this as a zext, that instruction is strictly faster
		// than any alternative. It also allows us to fold memory operands into the
		// shuffle in many cases.
		let zExt = LowerShuffleAsZeroOrAnyExtend(loc, MVT.v32i8, v1, v2, mask, zeroable, subtarget, dag);
		if (zExt.IsValid)
			return zExt;
		// Check for being able to broadcast a single element.
		let broadcast = LowerShuffleAsBroadcast(loc, MVT.v32i8, v1, v2, mask, subtarget, dag);
		if (broadcast.IsValid)
			return broadcast;
		let blend = LowerShuffleAsBlend(loc, MVT.v32i8, v1, v2, mask, zeroable, subtarget, dag);
		if (blend.IsValid)
			return blend;
		// Use dedicated unpack instructions for masks that match their pattern.
		let v = LowerShuffleWithUNPCK(loc, MVT.v32i8, v1, v2, mask, dag);
		if (v.IsValid)
			return v;
		// Use dedicated pack instructions for masks that match their pattern.
		let v = LowerShuffleWithPACK(loc, MVT.v32i8, v1, v2, mask, subtarget, dag);
		if (v.IsValid)
			return v;
		// Try to use lower using a truncation.
		let v = LowerShuffleAsVTRUNC(loc, MVT.v32i8, v1, v2, mask, zeroable, subtarget, dag);
		if (v.IsValid)
			return v;
		// Try to use shift instructions.
		let shift = LowerShuffleAsShift(loc, MVT.v32i8, v1, v2, mask, zeroable, subtarget, dag, false);
		if (shift.IsValid)
			return shift;
		// Try to use byte rotation instructions.
		let rotate = LowerShuffleAsByteRotate(loc, MVT.v32i8, v1, v2, mask, subtarget, dag);
		if (rotate.IsValid)
			return rotate;
		// Try to use bit rotation instructions.
		if (v2.IsUndef)
		{
			let rotate = LowerShuffleAsBitRotate(loc, MVT.v32i8, v1, mask, subtarget, dag);
			if (rotate.IsValid)
				return rotate;
		}
		// Try to create an in-lane repeating shuffle mask and then shuffle the
		// results into the target lanes.
		let v = LowerShuffleAsRepeatedMaskAndLanePermute(loc, MVT.v32i8, v1, v2, mask, subtarget, dag);
		if (v.IsValid)
			return v;
		// There are no generalized cross-lane shuffle operations available on i8
		// element types.
		if (v2.IsUndef && Is128BitLaneCrossingShuffleMask(MVT.v32i8, mask))
		{
			// Try to produce a fixed cross-128-bit lane permute followed by unpack
			// because that should be faster than the variable permute alternatives.
			let v = LowerShuffleWithUNPCK256(loc, MVT.v32i8, v1, v2, mask, dag);
			if (v.IsValid)
				return v;
			let v = LowerShuffleAsLanePermuteAndPermute(loc, MVT.v32i8, v1, v2, mask, dag, subtarget);
			if (v.IsValid)
				return v;
			return LowerShuffleAsLanePermuteAndShuffle(loc, MVT.v32i8, v1, v2, mask, dag, subtarget);
		}
		let pshufb = LowerShuffleWithPSHUFB(loc, MVT.v32i8, mask, v1, v2, zeroable, subtarget, dag);
		if (pshufb.IsValid)
			return pshufb;
		// AVX512VBMI can lower to VPERMB (non-VLX will pad to v64i8).
		if (subtarget.HasVBMI)
			return LowerShuffleWithPERMV(loc, MVT.v32i8, mask, v1, v2, subtarget, dag);
		// Try to simplify this by merging 128-bit lanes to enable a lane-based
		// shuffle.
		let result = LowerShuffleAsLanePermuteAndRepeatedMask(loc, MVT.v32i8, v1, v2, mask, subtarget, dag);
		if (result.IsValid)
			return result;
		// Try to permute the lanes and then use a per-lane permute.
		let v = LowerShuffleAsLanePermuteAndPermute(loc, MVT.v32i8, v1, v2, mask, dag, subtarget);
		if (v.IsValid)
			return v;
		// Look for {0, 8, 16, 24, 32, 40, 48, 56 } in the first 8 elements. Followed
		// by zeroable elements in the remaining 24 elements. Turn this into two
		// vmovqb instructions shuffled together.
		if (subtarget.HasVLX)
		{
			let v = LowerShuffleAsVTRUNCAndUnpack(loc, MVT.v32i8, v1, v2, mask, zeroable, dag);
			if (v.IsValid)
				return v;
		}
		// Try to match an interleave of two v32i8s and lower them as unpck and
		// permutes using ymms.
		if (!subtarget.HasAVX512)
		{
			let v = LowerShufflePairAsUNPCKAndPermute(loc, MVT.v32i8, v1, v2, mask, dag);
			if (v.IsValid)
				return v;
		}
		// Otherwise fall back on generic lowering.
		return LowerShuffleAsSplitOrBlend(loc, MVT.v32i8, v1, v2, mask, zeroable, subtarget, dag);
	}

	/// High-level routine to lower various 256-bit x86 vector shuffles.
	/// This routine either breaks down the specific type of a 256-bit x86 vector
	/// shuffle or splits it into two 128-bit shuffles and fuses the results back
	/// together based on the available instructions.
	static SDValue Lower256BitShuffle(SDLoc loc, Span<int32> mask, MVT type, SDValue v1, SDValue v2, APInt zeroable, X86Subtarget subtarget, SelectionDAG dag)
	{
		var v1;
		var v2;
		// If we have a single input to the zero element, insert that into V1 if we
		// can do so cheaply.
		let numElts = type.Count;
		int numV2Elements = CountIf(mask, scope (m) => m >= numElts);
		if ((numV2Elements == 1) && (mask[0] >= numElts))
		{
			let insertion = LowerShuffleAsElementInsertion(loc, type, v1, v2, mask, zeroable, subtarget, dag);
			if (insertion.IsValid)
				return insertion;
		}
		// Handle special cases where the lower or upper half is UNDEF.
		let v = LowerShuffleWithUndefHalf(loc, type, v1, v2, mask, subtarget, dag);
		if (v.IsValid)
			return v;
		// There is a really nice hard cut-over between AVX1 and AVX2 that means we
		// can check for those subtargets here and avoid much of the subtarget
		// querying in the per-vector-type lowering routines. With AVX1 we have
		// essentially *zero* ability to manipulate a 256-bit vector with integer
		// types. Since we'll use floating point types there eventually, just
		// immediately cast everything to a float and operate entirely in that domain.
		if (type.IsInteger && !subtarget.HasAVX2)
		{
			int elementBits = type.ScalarBits;
			if (elementBits < 32)
			{
				// No floating point type available, if we can't use the bit operations
				// for masking/blending then decompose into 128-bit vectors.
				let v = LowerShuffleAsBitMask(loc, type, v1, v2, mask, zeroable, subtarget, dag);
				if (v.IsValid)
					return v;
				let v = LowerShuffleAsBitBlend(loc, type, v1, v2, mask, dag);
				if (v.IsValid)
					return v;
				return SplitAndLowerShuffle(loc, type, v1, v2, mask, dag, false);
			}
			let fpVT = MVT.Vector(MVT.FloatingPoint(elementBits), type.Count);
			v1 = dag.GetBitcast(fpVT, v1);
			v2 = dag.GetBitcast(fpVT, v2);
			return dag.GetBitcast(type, dag.GetVectorShuffle(fpVT, loc, v1, v2, mask));
		}
		if ((type == MVT.v16f16) || (type == MVT.v16bf16))
		{
			v1 = dag.GetBitcast(MVT.v16i16, v1);
			v2 = dag.GetBitcast(MVT.v16i16, v2);
			return dag.GetBitcast(type, dag.GetVectorShuffle(MVT.v16i16, loc, v1, v2, mask));
		}
		switch (type)
		{
		case MVT.v4f64:
			return LowerV4F64Shuffle(loc, mask, zeroable, v1, v2, subtarget, dag);
		case MVT.v4i64:
			return LowerV4I64Shuffle(loc, mask, zeroable, v1, v2, subtarget, dag);
		case MVT.v8f32:
			return LowerV8F32Shuffle(loc, mask, zeroable, v1, v2, subtarget, dag);
		case MVT.v8i32:
			return LowerV8I32Shuffle(loc, mask, zeroable, v1, v2, subtarget, dag);
		case MVT.v16i16:
			return LowerV16I16Shuffle(loc, mask, zeroable, v1, v2, subtarget, dag);
		case MVT.v32i8:
			return LowerV32I8Shuffle(loc, mask, zeroable, v1, v2, subtarget, dag);
		default:
			Runtime.FatalError("Not a valid 256-bit x86 vector type!");
		}
	}

	/// Try to lower a vector shuffle as a 128-bit shuffles.
	static SDValue LowerV4X128Shuffle(SDLoc loc, MVT type, Span<int32> mask, APInt zeroable, SDValue v1, SDValue v2, X86Subtarget subtarget, SelectionDAG dag)
	{
		// To handle 256 bit vector requires VLX and most probably
		// function lowerV2X128VectorShuffle() is better solution.
		// TODO - use Zeroable like we do for lowerV2X128VectorShuffle?
		let widened128Mask = scope List<int32>();
		if (!CanWidenShuffleElements(mask, widened128Mask))
			return default;
		// Try to use an insert into a zero vector.
		if ((widened128Mask[0] == 0) && ((zeroable.ZExtValue & 0xf0) == 0xf0) && ((widened128Mask[1] == 1) || ((zeroable.ZExtValue & 0x0c) == 0x0c)))
		{
			int numElts = ((zeroable.ZExtValue & 0x0c) == 0x0c) ? 2 : 4;
			let subVT = MVT.Vector(type.Scalar, numElts);
			let loV = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, subVT, v1, dag.GetVectorIdxConstant(0, loc));
			return dag.GetNode(ISD.INSERT_SUBVECTOR, loc, type, GetZeroVector(type, subtarget, dag, loc), loV, dag.GetVectorIdxConstant(0, loc));
		}
		// Check for patterns which can be matched with a single insert of a 256-bit
		// subvector.
		let onlyUsesV1 = IsShuffleEquivalent(mask, int32[?](0, 1, 2, 3, 0, 1, 2, 3), v1, v2);
		if (onlyUsesV1 || IsShuffleEquivalent(mask, int32[?](0, 1, 2, 3, 8, 9, 10, 11), v1, v2))
		{
			let subVT = MVT.Vector(type.Scalar, 4);
			let subVec = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, subVT, onlyUsesV1 ? v1 : v2, dag.GetVectorIdxConstant(0, loc));
			return dag.GetNode(ISD.INSERT_SUBVECTOR, loc, type, v1, subVec, dag.GetVectorIdxConstant(4, loc));
		}
		// See if this is an insertion of the lower 128-bits of V2 into V1.
		var isInsert = true;
		int v2Index = -1;
		for (int i = 0; i < 4; i++)
		{
			if (widened128Mask[i] < 0)
				continue;
			// Make sure all V1 subvectors are in place.
			if (widened128Mask[i] < 4)
			{
				if (widened128Mask[i] != i)
				{
					isInsert = false;
					break;
				}
			}
			else
			{
				// Make sure we only have a single V2 index and its the lowest 128-bits.
				if ((v2Index >= 0) || (widened128Mask[i] != 4))
				{
					isInsert = false;
					break;
				}
				v2Index = i;
			}
		}
		if (isInsert && (v2Index >= 0))
		{
			let subVT = MVT.Vector(type.Scalar, 2);
			let subvec = dag.GetNode(ISD.EXTRACT_SUBVECTOR, loc, subVT, v2, dag.GetVectorIdxConstant(0, loc));
			return Insert128BitVector(v1, subvec, v2Index * 2, dag, loc);
		}
		// See if we can widen to a 256-bit lane shuffle, we're going to lose 128-lane
		// UNDEF info by lowering to X86ISD::SHUF128 anyway, so by widening where
		// possible we at least ensure the lanes stay sequential to help later
		// combines.
		let widened256Mask = scope List<int32>();
		if (CanWidenShuffleElements(widened128Mask, widened256Mask))
		{
			widened128Mask.Clear();
			VectorUtils.NarrowShuffleMaskElts(2, widened256Mask, widened128Mask);
		}
		// Try to lower to vshuf64x2/vshuf32x4.
		SDValue[?] ops = .(dag.GetUndef(type), dag.GetUndef(type));
		int32[?] permMask = .(-1, -1, -1, -1);
		// Ensure elements came from the same Op.
		for (int i = 0; i < 4; i++)
		{
			if (widened128Mask[i] < 0)
				continue;
			let op = (widened128Mask[i] >= 4) ? v2 : v1;
			int opIndex = i / 2;
			if (ops[opIndex].IsUndef)
				ops[opIndex] = op;
			else if (ops[opIndex] != op)
				return default;
			permMask[i] = widened128Mask[i] % 4;
		}
		return dag.GetNode(X86ISD.SHUF128, loc, type, ops[0], ops[1], GetV4X86ShuffleImm8ForMask(permMask, loc, dag));
	}

	/// Handle lowering of 8-lane 64-bit floating point shuffles.
	static SDValue LowerV8F64Shuffle(SDLoc loc, Span<int32> mask, APInt zeroable, SDValue v1, SDValue v2, X86Subtarget subtarget, SelectionDAG dag)
	{
		if (v2.IsUndef)
		{
			// Use low duplicate instructions for masks that match their pattern.
			if (IsShuffleEquivalent(mask, int32[?](0, 0, 2, 2, 4, 4, 6, 6), v1, v2))
				return dag.GetNode(X86ISD.MOVDDUP, loc, MVT.v8f64, v1);
			if (!Is128BitLaneCrossingShuffleMask(MVT.v8f64, mask))
			{
				// Non-half-crossing single input shuffles can be lowered with an
				// interleaved permutation.
				int vpermilpMask = BitIf(mask[0] == 1, 0) | BitIf(mask[1] == 1, 1) | BitIf(mask[2] == 3, 2) | BitIf(mask[3] == 3, 3) |
					BitIf(mask[4] == 5, 4) | BitIf(mask[5] == 5, 5) | BitIf(mask[6] == 7, 6) | BitIf(mask[7] == 7, 7);
				return dag.GetNode(X86ISD.VPERMILPI, loc, MVT.v8f64, v1, dag.GetTargetConstant((uint64)vpermilpMask, loc, MVT.i8));
			}
			let repeatedMask = scope List<int32>();
			if (Is256BitLaneRepeatedShuffleMask(MVT.v8f64, mask, repeatedMask))
				return dag.GetNode(X86ISD.VPERMI, loc, MVT.v8f64, v1, GetV4X86ShuffleImm8ForMask(repeatedMask, loc, dag));
		}
		let shuf128 = LowerV4X128Shuffle(loc, MVT.v8f64, mask, zeroable, v1, v2, subtarget, dag);
		if (shuf128.IsValid)
			return shuf128;
		let unpck = LowerShuffleWithUNPCK(loc, MVT.v8f64, v1, v2, mask, dag);
		if (unpck.IsValid)
			return unpck;
		// Check if the blend happens to exactly fit that of SHUFPD.
		let op = LowerShuffleWithSHUFPD(loc, MVT.v8f64, v1, v2, mask, zeroable, subtarget, dag);
		if (op.IsValid)
			return op;
		let v = LowerShuffleWithEXPAND(loc, MVT.v8f64, v1, v2, mask, zeroable, subtarget, dag);
		if (v.IsValid)
			return v;
		let blend = LowerShuffleAsBlend(loc, MVT.v8f64, v1, v2, mask, zeroable, subtarget, dag);
		if (blend.IsValid)
			return blend;
		return LowerShuffleWithPERMV(loc, MVT.v8f64, mask, v1, v2, subtarget, dag);
	}

	/// Handle lowering of 16-lane 32-bit floating point shuffles.
	static SDValue LowerV16F32Shuffle(SDLoc loc, Span<int32> mask, APInt zeroable, SDValue v1, SDValue v2, X86Subtarget subtarget, SelectionDAG dag)
	{
		// If the shuffle mask is repeated in each 128-bit lane, we have many more
		// options to efficiently lower the shuffle.
		let repeatedMask = scope List<int32>();
		if (Is128BitLaneRepeatedShuffleMask(MVT.v16f32, mask, repeatedMask))
		{
			// Use even/odd duplicate instructions for masks that match their pattern.
			if (IsShuffleEquivalent(repeatedMask, int32[?](0, 0, 2, 2), v1, v2))
				return dag.GetNode(X86ISD.MOVSLDUP, loc, MVT.v16f32, v1);
			if (IsShuffleEquivalent(repeatedMask, int32[?](1, 1, 3, 3), v1, v2))
				return dag.GetNode(X86ISD.MOVSHDUP, loc, MVT.v16f32, v1);
			if (v2.IsUndef)
				return dag.GetNode(X86ISD.VPERMILPI, loc, MVT.v16f32, v1, GetV4X86ShuffleImm8ForMask(repeatedMask, loc, dag));
			// Use dedicated unpack instructions for masks that match their pattern.
			let v = LowerShuffleWithUNPCK(loc, MVT.v16f32, v1, v2, mask, dag);
			if (v.IsValid)
				return v;
			let blend = LowerShuffleAsBlend(loc, MVT.v16f32, v1, v2, mask, zeroable, subtarget, dag);
			if (blend.IsValid)
				return blend;
			// Otherwise, fall back to a SHUFPS sequence.
			return LowerShuffleWithSHUFPS(loc, MVT.v16f32, repeatedMask, v1, v2, dag);
		}
		let blend = LowerShuffleAsBlend(loc, MVT.v16f32, v1, v2, mask, zeroable, subtarget, dag);
		if (blend.IsValid)
			return blend;
		let zExt = LowerShuffleAsZeroOrAnyExtend(loc, MVT.v16i32, v1, v2, mask, zeroable, subtarget, dag);
		if (zExt.IsValid)
			return dag.GetBitcast(MVT.v16f32, zExt);
		// Try to create an in-lane repeating shuffle mask and then shuffle the
		// results into the target lanes.
		let v = LowerShuffleAsRepeatedMaskAndLanePermute(loc, MVT.v16f32, v1, v2, mask, subtarget, dag);
		if (v.IsValid)
			return v;
		// If we have a single input shuffle with different shuffle patterns in the
		// 128-bit lanes and don't lane cross, use variable mask VPERMILPS.
		if (v2.IsUndef && !Is128BitLaneCrossingShuffleMask(MVT.v16f32, mask))
		{
			let vPermMask = GetConstVector(mask, MVT.v16i32, dag, loc, true);
			return dag.GetNode(X86ISD.VPERMILPV, loc, MVT.v16f32, v1, vPermMask);
		}
		// If we have AVX512F support, we can use VEXPAND.
		let v = LowerShuffleWithEXPAND(loc, MVT.v16f32, v1, v2, mask, zeroable, subtarget, dag);
		if (v.IsValid)
			return v;
		return LowerShuffleWithPERMV(loc, MVT.v16f32, mask, v1, v2, subtarget, dag);
	}

	/// Handle lowering of 8-lane 64-bit integer shuffles.
	static SDValue LowerV8I64Shuffle(SDLoc loc, Span<int32> mask, APInt zeroable, SDValue v1, SDValue v2, X86Subtarget subtarget, SelectionDAG dag)
	{
		// Try to use shift instructions if fast.
		if (subtarget.PreferLowerShuffleAsShift)
		{
			let shift = LowerShuffleAsShift(loc, MVT.v8i64, v1, v2, mask, zeroable, subtarget, dag, true);
			if (shift.IsValid)
				return shift;
		}
		if (v2.IsUndef)
		{
			// When the shuffle is mirrored between the 128-bit lanes of the unit, we
			// can use lower latency instructions that will operate on all four
			// 128-bit lanes.
			let repeated128Mask = scope List<int32>();
			if (Is128BitLaneRepeatedShuffleMask(MVT.v8i64, mask, repeated128Mask))
			{
				let pshufdMask = scope List<int32>();
				VectorUtils.NarrowShuffleMaskElts(2, repeated128Mask, pshufdMask);
				return dag.GetBitcast(MVT.v8i64, dag.GetNode(X86ISD.PSHUFD, loc, MVT.v16i32, dag.GetBitcast(MVT.v16i32, v1), GetV4X86ShuffleImm8ForMask(pshufdMask,
					loc, dag)));
			}
			let repeated256Mask = scope List<int32>();
			if (Is256BitLaneRepeatedShuffleMask(MVT.v8i64, mask, repeated256Mask))
				return dag.GetNode(X86ISD.VPERMI, loc, MVT.v8i64, v1, GetV4X86ShuffleImm8ForMask(repeated256Mask, loc, dag));
		}
		let shuf128 = LowerV4X128Shuffle(loc, MVT.v8i64, mask, zeroable, v1, v2, subtarget, dag);
		if (shuf128.IsValid)
			return shuf128;
		// Try to use shift instructions.
		let shift = LowerShuffleAsShift(loc, MVT.v8i64, v1, v2, mask, zeroable, subtarget, dag, false);
		if (shift.IsValid)
			return shift;
		// Try to use VALIGN.
		let rotate = LowerShuffleAsVALIGN(loc, MVT.v8i64, v1, v2, mask, zeroable, subtarget, dag);
		if (rotate.IsValid)
			return rotate;
		// Try to use PALIGNR.
		if (subtarget.HasBWI)
		{
			let rotate = LowerShuffleAsByteRotate(loc, MVT.v8i64, v1, v2, mask, subtarget, dag);
			if (rotate.IsValid)
				return rotate;
		}
		let unpck = LowerShuffleWithUNPCK(loc, MVT.v8i64, v1, v2, mask, dag);
		if (unpck.IsValid)
			return unpck;
		// If we have AVX512F support, we can use VEXPAND.
		let v = LowerShuffleWithEXPAND(loc, MVT.v8i64, v1, v2, mask, zeroable, subtarget, dag);
		if (v.IsValid)
			return v;
		let blend = LowerShuffleAsBlend(loc, MVT.v8i64, v1, v2, mask, zeroable, subtarget, dag);
		if (blend.IsValid)
			return blend;
		return LowerShuffleWithPERMV(loc, MVT.v8i64, mask, v1, v2, subtarget, dag);
	}

	/// Handle lowering of 16-lane 32-bit integer shuffles.
	static SDValue LowerV16I32Shuffle(SDLoc loc, Span<int32> mask, APInt zeroable, SDValue v1, SDValue v2, X86Subtarget subtarget, SelectionDAG dag)
	{
		int numV2Elements = CountIf(mask, scope (m) => m >= 16);
		// Whenever we can lower this as a zext, that instruction is strictly faster
		// than any alternative. It also allows us to fold memory operands into the
		// shuffle in many cases.
		let zExt = LowerShuffleAsZeroOrAnyExtend(loc, MVT.v16i32, v1, v2, mask, zeroable, subtarget, dag);
		if (zExt.IsValid)
			return zExt;
		// Try to use shift instructions if fast.
		if (subtarget.PreferLowerShuffleAsShift)
		{
			let shift = LowerShuffleAsShift(loc, MVT.v16i32, v1, v2, mask, zeroable, subtarget, dag, true);
			if (shift.IsValid)
				return shift;
			if (numV2Elements == 0)
			{
				let rotate = LowerShuffleAsBitRotate(loc, MVT.v16i32, v1, mask, subtarget, dag);
				if (rotate.IsValid)
					return rotate;
			}
		}
		// If the shuffle mask is repeated in each 128-bit lane we can use more
		// efficient instructions that mirror the shuffles across the four 128-bit
		// lanes.
		let repeatedMask = scope List<int32>();
		let is128BitLaneRepeatedShuffle = Is128BitLaneRepeatedShuffleMask(MVT.v16i32, mask, repeatedMask);
		if (is128BitLaneRepeatedShuffle)
		{
			if (v2.IsUndef)
				return dag.GetNode(X86ISD.PSHUFD, loc, MVT.v16i32, v1, GetV4X86ShuffleImm8ForMask(repeatedMask, loc, dag));
			// Use dedicated unpack instructions for masks that match their pattern.
			let v = LowerShuffleWithUNPCK(loc, MVT.v16i32, v1, v2, mask, dag);
			if (v.IsValid)
				return v;
		}
		// Try to use shift instructions.
		let shift = LowerShuffleAsShift(loc, MVT.v16i32, v1, v2, mask, zeroable, subtarget, dag, false);
		if (shift.IsValid)
			return shift;
		if (!subtarget.PreferLowerShuffleAsShift && (numV2Elements != 0))
		{
			let rotate = LowerShuffleAsBitRotate(loc, MVT.v16i32, v1, mask, subtarget, dag);
			if (rotate.IsValid)
				return rotate;
		}
		// Try to use VALIGN.
		let rotate = LowerShuffleAsVALIGN(loc, MVT.v16i32, v1, v2, mask, zeroable, subtarget, dag);
		if (rotate.IsValid)
			return rotate;
		// Try to use byte rotation instructions.
		if (subtarget.HasBWI)
		{
			let rotate = LowerShuffleAsByteRotate(loc, MVT.v16i32, v1, v2, mask, subtarget, dag);
			if (rotate.IsValid)
				return rotate;
		}
		// Assume that a single SHUFPS is faster than using a permv shuffle.
		// If some CPU is harmed by the domain switch, we can fix it in a later pass.
		if (is128BitLaneRepeatedShuffle && IsSingleSHUFPSMask(repeatedMask))
		{
			let castV1 = dag.GetBitcast(MVT.v16f32, v1);
			let castV2 = dag.GetBitcast(MVT.v16f32, v2);
			let shufPS = LowerShuffleWithSHUFPS(loc, MVT.v16f32, repeatedMask, castV1, castV2, dag);
			return dag.GetBitcast(MVT.v16i32, shufPS);
		}
		// Try to create an in-lane repeating shuffle mask and then shuffle the
		// results into the target lanes.
		let v = LowerShuffleAsRepeatedMaskAndLanePermute(loc, MVT.v16i32, v1, v2, mask, subtarget, dag);
		if (v.IsValid)
			return v;
		// If we have AVX512F support, we can use VEXPAND.
		let v = LowerShuffleWithEXPAND(loc, MVT.v16i32, v1, v2, mask, zeroable, subtarget, dag);
		if (v.IsValid)
			return v;
		let blend = LowerShuffleAsBlend(loc, MVT.v16i32, v1, v2, mask, zeroable, subtarget, dag);
		if (blend.IsValid)
			return blend;
		return LowerShuffleWithPERMV(loc, MVT.v16i32, mask, v1, v2, subtarget, dag);
	}

	/// Handle lowering of 32-lane 16-bit integer shuffles.
	static SDValue LowerV32I16Shuffle(SDLoc loc, Span<int32> mask, APInt zeroable, SDValue v1, SDValue v2, X86Subtarget subtarget, SelectionDAG dag)
	{
		// Whenever we can lower this as a zext, that instruction is strictly faster
		// than any alternative. It also allows us to fold memory operands into the
		// shuffle in many cases.
		let zExt = LowerShuffleAsZeroOrAnyExtend(loc, MVT.v32i16, v1, v2, mask, zeroable, subtarget, dag);
		if (zExt.IsValid)
			return zExt;
		// Use dedicated unpack instructions for masks that match their pattern.
		let v = LowerShuffleWithUNPCK(loc, MVT.v32i16, v1, v2, mask, dag);
		if (v.IsValid)
			return v;
		// Use dedicated pack instructions for masks that match their pattern.
		let v = LowerShuffleWithPACK(loc, MVT.v32i16, v1, v2, mask, subtarget, dag);
		if (v.IsValid)
			return v;
		// Try to use shift instructions.
		let shift = LowerShuffleAsShift(loc, MVT.v32i16, v1, v2, mask, zeroable, subtarget, dag, false);
		if (shift.IsValid)
			return shift;
		// Try to use byte rotation instructions.
		let rotate = LowerShuffleAsByteRotate(loc, MVT.v32i16, v1, v2, mask, subtarget, dag);
		if (rotate.IsValid)
			return rotate;
		if (v2.IsUndef)
		{
			// Try to use bit rotation instructions.
			let rotate = LowerShuffleAsBitRotate(loc, MVT.v32i16, v1, mask, subtarget, dag);
			if (rotate.IsValid)
				return rotate;
			let repeatedMask = scope List<int32>();
			if (Is128BitLaneRepeatedShuffleMask(MVT.v32i16, mask, repeatedMask))
			{
				// As this is a single-input shuffle, the repeated mask should be
				// a strictly valid v8i16 mask that we can pass through to the v8i16
				// lowering to handle even the v32 case.
				return LowerV8I16GeneralSingleInputShuffle(loc, MVT.v32i16, v1, repeatedMask, subtarget, dag);
			}
		}
		let blend = LowerShuffleAsBlend(loc, MVT.v32i16, v1, v2, mask, zeroable, subtarget, dag);
		if (blend.IsValid)
			return blend;
		let pshufb = LowerShuffleWithPSHUFB(loc, MVT.v32i16, mask, v1, v2, zeroable, subtarget, dag);
		if (pshufb.IsValid)
			return pshufb;
		// Try to simplify this by merging 128-bit lanes to enable a lane-based
		// shuffle.
		if (!v2.IsUndef)
		{
			let result = LowerShuffleAsLanePermuteAndRepeatedMask(loc, MVT.v32i16, v1, v2, mask, subtarget, dag);
			if (result.IsValid)
				return result;
		}
		return LowerShuffleWithPERMV(loc, MVT.v32i16, mask, v1, v2, subtarget, dag);
	}

	/// Handle lowering of 64-lane 8-bit integer shuffles.
	static SDValue LowerV64I8Shuffle(SDLoc loc, Span<int32> mask, APInt zeroable, SDValue v1, SDValue v2, X86Subtarget subtarget, SelectionDAG dag)
	{
		// Whenever we can lower this as a zext, that instruction is strictly faster
		// than any alternative. It also allows us to fold memory operands into the
		// shuffle in many cases.
		let zExt = LowerShuffleAsZeroOrAnyExtend(loc, MVT.v64i8, v1, v2, mask, zeroable, subtarget, dag);
		if (zExt.IsValid)
			return zExt;
		// Use dedicated unpack instructions for masks that match their pattern.
		let v = LowerShuffleWithUNPCK(loc, MVT.v64i8, v1, v2, mask, dag);
		if (v.IsValid)
			return v;
		// Use dedicated pack instructions for masks that match their pattern.
		let v = LowerShuffleWithPACK(loc, MVT.v64i8, v1, v2, mask, subtarget, dag);
		if (v.IsValid)
			return v;
		// Try to use shift instructions.
		let shift = LowerShuffleAsShift(loc, MVT.v64i8, v1, v2, mask, zeroable, subtarget, dag, false);
		if (shift.IsValid)
			return shift;
		// Try to use byte rotation instructions.
		let rotate = LowerShuffleAsByteRotate(loc, MVT.v64i8, v1, v2, mask, subtarget, dag);
		if (rotate.IsValid)
			return rotate;
		// Try to use bit rotation instructions.
		if (v2.IsUndef)
		{
			let rotate = LowerShuffleAsBitRotate(loc, MVT.v64i8, v1, mask, subtarget, dag);
			if (rotate.IsValid)
				return rotate;
		}
		// Lower as AND if possible.
		let masked = LowerShuffleAsBitMask(loc, MVT.v64i8, v1, v2, mask, zeroable, subtarget, dag);
		if (masked.IsValid)
			return masked;
		let pshufb = LowerShuffleWithPSHUFB(loc, MVT.v64i8, mask, v1, v2, zeroable, subtarget, dag);
		if (pshufb.IsValid)
			return pshufb;
		// Try to create an in-lane repeating shuffle mask and then shuffle the
		// results into the target lanes.
		// FIXME: Avoid on VBMI targets as the post lane permute often interferes
		// with shuffle combining (should be fixed by topological DAG sorting).
		if (!subtarget.HasVBMI)
		{
			let v = LowerShuffleAsRepeatedMaskAndLanePermute(loc, MVT.v64i8, v1, v2, mask, subtarget, dag);
			if (v.IsValid)
				return v;
		}
		let result = LowerShuffleAsLanePermuteAndPermute(loc, MVT.v64i8, v1, v2, mask, dag, subtarget);
		if (result.IsValid)
			return result;
		let blend = LowerShuffleAsBlend(loc, MVT.v64i8, v1, v2, mask, zeroable, subtarget, dag);
		if (blend.IsValid)
			return blend;
		if (!Is128BitLaneCrossingShuffleMask(MVT.v64i8, mask))
		{
			// Use PALIGNR+Permute if possible - permute might become PSHUFB but the
			// PALIGNR will be cheaper than the second PSHUFB+OR.
			let v = LowerShuffleAsByteRotateAndPermute(loc, MVT.v64i8, v1, v2, mask, subtarget, dag);
			if (v.IsValid)
				return v;
			// VBMI can use VPERMV/VPERMV3 byte shuffles more efficiently than
			// OR(PSHUFB,PSHUFB).
			if (subtarget.HasVBMI)
				return LowerShuffleWithPERMV(loc, MVT.v64i8, mask, v1, v2, subtarget, dag);
			// If we can't directly blend but can use PSHUFB, that will be better as it
			// can both shuffle and set up the inefficient blend.
			bool v1InUse = false;
			bool v2InUse = false;
			return LowerShuffleAsBlendOfPSHUFBs(loc, MVT.v64i8, v1, v2, mask, zeroable, dag, ref v1InUse, ref v2InUse);
		}
		// Try to simplify this by merging 128-bit lanes to enable a lane-based
		// shuffle.
		if (!v2.IsUndef)
		{
			let result = LowerShuffleAsLanePermuteAndRepeatedMask(loc, MVT.v64i8, v1, v2, mask, subtarget, dag);
			if (result.IsValid)
				return result;
		}
		// VBMI can use VPERMV/VPERMV3 byte shuffles.
		if (subtarget.HasVBMI)
			return LowerShuffleWithPERMV(loc, MVT.v64i8, mask, v1, v2, subtarget, dag);
		return SplitAndLowerShuffle(loc, MVT.v64i8, v1, v2, mask, dag, false);
	}

	/// High-level routine to lower various 512-bit x86 vector shuffles.
	/// This routine either breaks down the specific type of a 512-bit x86 vector
	/// shuffle or splits it into two 256-bit shuffles and fuses the results back
	/// together based on the available instructions.
	static SDValue Lower512BitShuffle(SDLoc loc, Span<int32> mask, MVT type, SDValue v1, SDValue v2, APInt zeroable, X86Subtarget subtarget, SelectionDAG dag)
	{
		var v1;
		var v2;
		// If we have a single input to the zero element, insert that into V1 if we
		// can do so cheaply.
		let numElts = mask.Count;
		int numV2Elements = CountIf(mask, scope (m) => m >= numElts);
		if ((numV2Elements == 1) && (mask[0] >= numElts))
		{
			let insertion = LowerShuffleAsElementInsertion(loc, type, v1, v2, mask, zeroable, subtarget, dag);
			if (insertion.IsValid)
				return insertion;
		}
		// Handle special cases where the lower or upper half is UNDEF.
		let v = LowerShuffleWithUndefHalf(loc, type, v1, v2, mask, subtarget, dag);
		if (v.IsValid)
			return v;
		// Check for being able to broadcast a single element.
		let broadcast = LowerShuffleAsBroadcast(loc, type, v1, v2, mask, subtarget, dag);
		if (broadcast.IsValid)
			return broadcast;
		if (((type == MVT.v32i16) || (type == MVT.v64i8)) && !subtarget.HasBWI)
		{
			// Try using bit ops for masking and blending before falling back to
			// splitting.
			let v = LowerShuffleAsBitMask(loc, type, v1, v2, mask, zeroable, subtarget, dag);
			if (v.IsValid)
				return v;
			let v = LowerShuffleAsBitBlend(loc, type, v1, v2, mask, dag);
			if (v.IsValid)
				return v;
			return SplitAndLowerShuffle(loc, type, v1, v2, mask, dag, false);
		}
		if ((type == MVT.v32f16) || (type == MVT.v32bf16))
		{
			if (!subtarget.HasBWI)
				return SplitAndLowerShuffle(loc, type, v1, v2, mask, dag, false);
			v1 = dag.GetBitcast(MVT.v32i16, v1);
			v2 = dag.GetBitcast(MVT.v32i16, v2);
			return dag.GetBitcast(type, dag.GetVectorShuffle(MVT.v32i16, loc, v1, v2, mask));
		}
		// Dispatch to each element type for lowering. If we don't have support for
		// specific element type shuffles at 512 bits, immediately split them and
		// lower them. Each lowering routine of a given type is allowed to assume that
		// the requisite ISA extensions for that element type are available.
		switch (type)
		{
		case MVT.v8f64:
			return LowerV8F64Shuffle(loc, mask, zeroable, v1, v2, subtarget, dag);
		case MVT.v16f32:
			return LowerV16F32Shuffle(loc, mask, zeroable, v1, v2, subtarget, dag);
		case MVT.v8i64:
			return LowerV8I64Shuffle(loc, mask, zeroable, v1, v2, subtarget, dag);
		case MVT.v16i32:
			return LowerV16I32Shuffle(loc, mask, zeroable, v1, v2, subtarget, dag);
		case MVT.v32i16:
			return LowerV32I16Shuffle(loc, mask, zeroable, v1, v2, subtarget, dag);
		case MVT.v64i8:
			return LowerV64I8Shuffle(loc, mask, zeroable, v1, v2, subtarget, dag);
		default:
			Runtime.FatalError("Not a valid 512-bit x86 vector type!");
		}
	}
}
