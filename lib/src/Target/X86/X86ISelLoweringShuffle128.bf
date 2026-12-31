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
	/// Handle lowering of 2-lane 64-bit floating point shuffles.
	/// This is the basis function for the 2-lane 64-bit shuffles as we have full
	/// support for floating point shuffles but not integer shuffles. These
	/// instructions will incur a domain crossing penalty on some chips though so
	/// it is better to avoid lowering through this for integer vectors where
	/// possible.
	static SDValue LowerV2F64Shuffle(SDLoc loc, Span<int32> mask, APInt zeroable, SDValue v1, SDValue v2, X86Subtarget subtarget, SelectionDAG dag)
	{
		if (v2.IsUndef)
		{
			// Check for being able to broadcast a single element.
			let broadcast = LowerShuffleAsBroadcast(loc, MVT.v2f64, v1, v2, mask, subtarget, dag);
			if (broadcast.IsValid)
				return broadcast;
			// Straight shuffle of a single input vector. Simulate this by using the
			// single input as both of the "inputs" to this instruction..
			int shufpdMask = BitIf(mask[0] == 1, 0) | BitIf(mask[1] == 1, 1);
			if (subtarget.HasAVX)
			{
				// If we have AVX, we can use VPERMILPS which will allow folding a load
				// into the shuffle.
				return dag.GetNode(X86ISD.VPERMILPI, loc, MVT.v2f64, v1, dag.GetTargetConstant((uint64)shufpdMask, loc, MVT.i8));
			}
			return dag.GetNode(X86ISD.SHUFP, loc, MVT.v2f64, (mask[0] == cSentinelUndef) ? dag.GetUndef(MVT.v2f64) : v1, (mask[1] == cSentinelUndef) ?
				dag.GetUndef(MVT.v2f64) : v1, dag.GetTargetConstant((uint64)shufpdMask, loc, MVT.i8));
		}
		if (subtarget.HasAVX2)
		{
			let extract = LowerShuffleOfExtractsAsVperm(loc, v1, v2, mask, dag);
			if (extract.IsValid)
				return extract;
		}
		// When loading a scalar and then shuffling it into a vector we can often do
		// the insertion cheaply.
		let insertion = LowerShuffleAsElementInsertion(loc, MVT.v2f64, v1, v2, mask, zeroable, subtarget, dag);
		if (insertion.IsValid)
			return insertion;
		// Try inverting the insertion since for v2 masks it is easy to do and we
		// can't reliably sort the mask one way or the other.
		int32[?] inverseMask = .((mask[0] < 0) ? -1 : (mask[0] ^ 2), (mask[1] < 0) ? -1 : (mask[1] ^ 2));
		let insertion = LowerShuffleAsElementInsertion(loc, MVT.v2f64, v2, v1, inverseMask, zeroable, subtarget, dag);
		if (insertion.IsValid)
			return insertion;
		// Try to use one of the special instruction patterns to handle two common
		// blend patterns if a zero-blend above didn't work.
		if (IsShuffleEquivalent(mask, int32[?](0, 3), v1, v2) || IsShuffleEquivalent(mask, int32[?](1, 3), v1, v2))
		{
			let v1s = GetScalarValueForVectorElement(v1, mask[0], dag);
			if (v1s.IsValid)
				return dag.GetNode(X86ISD.MOVSD, loc, MVT.v2f64, v2, dag.GetNode(ISD.SCALAR_TO_VECTOR, loc, MVT.v2f64, v1s));
		}
		if (subtarget.HasSSE41)
		{
			let blend = LowerShuffleAsBlend(loc, MVT.v2f64, v1, v2, mask, zeroable, subtarget, dag);
			if (blend.IsValid)
				return blend;
		}
		// Use dedicated unpack instructions for masks that match their pattern.
		let v = LowerShuffleWithUNPCK(loc, MVT.v2f64, v1, v2, mask, dag);
		if (v.IsValid)
			return v;
		int shufpdMask = BitIf(mask[0] == 1, 0) | BitIf((mask[1] - 2) == 1, 1);
		return dag.GetNode(X86ISD.SHUFP, loc, MVT.v2f64, v1, v2, dag.GetTargetConstant((uint64)shufpdMask, loc, MVT.i8));
	}

	/// Handle lowering of 2-lane 64-bit integer shuffles.
	/// Tries to lower a 2-lane 64-bit shuffle using shuffle operations provided by
	/// the integer unit to minimize domain crossing penalties. However, for blends
	/// it falls back to the floating point shuffle operation with appropriate bit
	/// casting.
	static SDValue LowerV2I64Shuffle(SDLoc loc, Span<int32> mask, APInt zeroable, SDValue v1, SDValue v2, X86Subtarget subtarget, SelectionDAG dag)
	{
		var v1;
		var v2;
		if (v2.IsUndef)
		{
			// Check for being able to broadcast a single element.
			let broadcast = LowerShuffleAsBroadcast(loc, MVT.v2i64, v1, v2, mask, subtarget, dag);
			if (broadcast.IsValid)
				return broadcast;
			// Straight shuffle of a single input vector. For everything from SSE2
			// onward this has a single fast instruction with no scary immediates.
			// We have to map the mask as it is actually a v4i32 shuffle instruction.
			v1 = dag.GetBitcast(MVT.v4i32, v1);
			int32[?] widenedMask = .((mask[0] < 0) ? -1 : (mask[0] * 2), (mask[0] < 0) ? -1 : ((mask[0] * 2) + 1), (mask[1] < 0) ?
				-1 : (mask[1] * 2), (mask[1] < 0) ? -1 : ((mask[1] * 2) + 1));
			return dag.GetBitcast(MVT.v2i64, dag.GetNode(X86ISD.PSHUFD, loc, MVT.v4i32, v1, GetV4X86ShuffleImm8ForMask(widenedMask, loc, dag)));
		}
		if (subtarget.HasAVX2)
		{
			let extract = LowerShuffleOfExtractsAsVperm(loc, v1, v2, mask, dag);
			if (extract.IsValid)
				return extract;
		}
		// Try to use shift instructions.
		let shift = LowerShuffleAsShift(loc, MVT.v2i64, v1, v2, mask, zeroable, subtarget, dag, false);
		if (shift.IsValid)
			return shift;
		// When loading a scalar and then shuffling it into a vector we can often do
		// the insertion cheaply.
		let insertion = LowerShuffleAsElementInsertion(loc, MVT.v2i64, v1, v2, mask, zeroable, subtarget, dag);
		if (insertion.IsValid)
			return insertion;
		// Try inverting the insertion since for v2 masks it is easy to do and we
		// can't reliably sort the mask one way or the other.
		int32[?] inverseMask = .(mask[0] ^ 2, mask[1] ^ 2);
		let insertion = LowerShuffleAsElementInsertion(loc, MVT.v2i64, v2, v1, inverseMask, zeroable, subtarget, dag);
		if (insertion.IsValid)
			return insertion;
		// We have different paths for blend lowering, but they all must use the
		// *exact* same predicate.
		let isBlendSupported = subtarget.HasSSE41;
		if (isBlendSupported)
		{
			let blend = LowerShuffleAsBlend(loc, MVT.v2i64, v1, v2, mask, zeroable, subtarget, dag);
			if (blend.IsValid)
				return blend;
		}
		// Use dedicated unpack instructions for masks that match their pattern.
		let v = LowerShuffleWithUNPCK(loc, MVT.v2i64, v1, v2, mask, dag);
		if (v.IsValid)
			return v;
		// Try to use byte rotation instructions.
		// Its more profitable for pre-SSSE3 to use shuffles/unpacks.
		if (subtarget.HasSSSE3)
		{
			if (subtarget.HasVLX)
			{
				let rotate = LowerShuffleAsVALIGN(loc, MVT.v2i64, v1, v2, mask, zeroable, subtarget, dag);
				if (rotate.IsValid)
					return rotate;
			}
			let rotate = LowerShuffleAsByteRotate(loc, MVT.v2i64, v1, v2, mask, subtarget, dag);
			if (rotate.IsValid)
				return rotate;
		}
		// If we have direct support for blends, we should lower by decomposing into
		// a permute. That will be faster than the domain cross.
		if (isBlendSupported)
			return LowerShuffleAsDecomposedShuffleMerge(loc, MVT.v2i64, v1, v2, mask, zeroable, subtarget, dag);
		// We implement this with SHUFPD which is pretty lame because it will likely
		// incur 2 cycles of stall for integer vectors on Nehalem and older chips.
		// However, all the alternatives are still more cycles and newer chips don't
		// have this problem. It would be really nice if x86 had better shuffles here.
		v1 = dag.GetBitcast(MVT.v2f64, v1);
		v2 = dag.GetBitcast(MVT.v2f64, v2);
		return dag.GetBitcast(MVT.v2i64, dag.GetVectorShuffle(MVT.v2f64, loc, v1, v2, mask));
	}

	/// Lower a vector shuffle using the SHUFPS instruction.
	/// This is a helper routine dedicated to lowering vector shuffles using SHUFPS.
	/// It makes no assumptions about whether this is the *best* lowering, it simply
	/// uses it.
	static SDValue LowerShuffleWithSHUFPS(SDLoc loc, MVT type, Span<int32> mask, SDValue v1, SDValue v2, SelectionDAG dag)
	{
		var v1;
		var v2;
		var lowV = v1;
		var highV = v2;
		let newMask = scope List<int32>(mask);
		int numV2Elements = CountIf(mask, scope (m) => m >= 4);
		if (numV2Elements == 1)
		{
			int v2Index = FindIf(mask, scope (m) => m >= 4);
			// Compute the index adjacent to V2Index and in the same half by toggling
			// the low bit.
			int v2AdjIndex = v2Index ^ 1;
			if (mask[v2AdjIndex] < 0)
			{
				// Handles all the cases where we have a single V2 element and an undef.
				// This will only ever happen in the high lanes because we commute the
				// vector otherwise.
				if (v2Index < 2)
					Swap!(lowV, highV);
				newMask[v2Index] -= 4;
			}
			else
			{
				// Handle the case where the V2 element ends up adjacent to a V1 element.
				// To make this work, blend them together as the first step.
				let v1Index = v2AdjIndex;
				int32[?] blendMask = .(mask[v2Index] - 4, 0, mask[v1Index], 0);
				v2 = dag.GetNode(X86ISD.SHUFP, loc, type, v2, v1, GetV4X86ShuffleImm8ForMask(blendMask, loc, dag));
				// Now proceed to reconstruct the final blend as we have the necessary
				// high or low half formed.
				if (v2Index < 2)
				{
					lowV = v2;
					highV = v1;
				}
				else
					highV = v2;
				newMask[v1Index] = 2;
				// We put the V1 element in V2[2].
				newMask[v2Index] = 0;
				// We shifted the V2 element into V2[0].
			}
		}
		else if (numV2Elements == 2)
		{
			if ((mask[0] < 4) && (mask[1] < 4))
			{
				// Handle the easy case where we have V1 in the low lanes and V2 in the
				// high lanes.
				newMask[2] -= 4;
				newMask[3] -= 4;
			}
			else if ((mask[2] < 4) && (mask[3] < 4))
			{
				// We also handle the reversed case because this utility may get called
				// when we detect a SHUFPS pattern but can't easily commute the shuffle to
				// arrange things in the right direction.
				newMask[0] -= 4;
				newMask[1] -= 4;
				highV = v1;
				lowV = v2;
			}
			else
			{
				// We have a mixture of V1 and V2 in both low and high lanes. Rather than
				// trying to place elements directly, just blend them and set up the final
				// shuffle to place them.
				// The first two blend mask elements are for V1, the second two are for
				// V2.
				int32[?] blendMask = .((mask[0] < 4) ? mask[0] : mask[1], (mask[2] < 4) ? mask[2] : mask[3], ((mask[0] >= 4) ? mask[0] : mask[1]) - 4, ((mask[2] >= 4) ?
					mask[2] : mask[3]) - 4);
				v1 = dag.GetNode(X86ISD.SHUFP, loc, type, v1, v2, GetV4X86ShuffleImm8ForMask(blendMask, loc, dag));
				// Now we do a normal shuffle of V1 by giving V1 as both operands to
				// a blend.
				lowV = highV = v1;
				newMask[0] = (mask[0] < 4) ? 0 : 2;
				newMask[1] = (mask[0] < 4) ? 2 : 0;
				newMask[2] = (mask[2] < 4) ? 1 : 3;
				newMask[3] = (mask[2] < 4) ? 3 : 1;
			}
		}
		else if (numV2Elements == 3)
		{
			// Ideally canonicalizeShuffleMaskWithCommute should have caught this, but
			// we can get here due to other paths (e.g repeated mask matching) that we
			// don't want to do another round of lowerVECTOR_SHUFFLE.
			ShuffleVectorSDNode.CommuteMask(newMask);
			return LowerShuffleWithSHUFPS(loc, type, newMask, v2, v1, dag);
		}
		return dag.GetNode(X86ISD.SHUFP, loc, type, lowV, highV, GetV4X86ShuffleImm8ForMask(newMask, loc, dag));
	}

	/// Lower 4-lane 32-bit floating point shuffles.
	/// Uses instructions exclusively from the floating point unit to minimize
	/// domain crossing penalties, as these are sufficient to implement all v4f32
	/// shuffles.
	static SDValue LowerV4F32Shuffle(SDLoc loc, Span<int32> mask, APInt zeroable, SDValue v1, SDValue v2, X86Subtarget subtarget, SelectionDAG dag)
	{
		if (subtarget.HasSSE41)
		{
			let blend = LowerShuffleAsBlend(loc, MVT.v4f32, v1, v2, mask, zeroable, subtarget, dag);
			if (blend.IsValid)
				return blend;
		}
		int numV2Elements = CountIf(mask, scope (m) => m >= 4);
		if (numV2Elements == 0)
		{
			// Check for being able to broadcast a single element.
			let broadcast = LowerShuffleAsBroadcast(loc, MVT.v4f32, v1, v2, mask, subtarget, dag);
			if (broadcast.IsValid)
				return broadcast;
			// Use even/odd duplicate instructions for masks that match their pattern.
			if (subtarget.HasSSE3)
			{
				if (IsShuffleEquivalent(mask, int32[?](0, 0, 2, 2), v1, v2))
					return dag.GetNode(X86ISD.MOVSLDUP, loc, MVT.v4f32, v1);
				if (IsShuffleEquivalent(mask, int32[?](1, 1, 3, 3), v1, v2))
					return dag.GetNode(X86ISD.MOVSHDUP, loc, MVT.v4f32, v1);
			}
			if (subtarget.HasAVX)
			{
				// If we have AVX, we can use VPERMILPS which will allow folding a load
				// into the shuffle.
				return dag.GetNode(X86ISD.VPERMILPI, loc, MVT.v4f32, v1, GetV4X86ShuffleImm8ForMask(mask, loc, dag));
			}
			// Use MOVLHPS/MOVHLPS to simulate unary shuffles. These are only valid
			// in SSE1 because otherwise they are widened to v2f64 and never get here.
			if (!subtarget.HasSSE2)
			{
				if (IsShuffleEquivalent(mask, int32[?](0, 1, 0, 1), v1, v2))
					return dag.GetNode(X86ISD.MOVLHPS, loc, MVT.v4f32, v1, v1);
				if (IsShuffleEquivalent(mask, int32[?](2, 3, 2, 3), v1, v2))
					return dag.GetNode(X86ISD.MOVHLPS, loc, MVT.v4f32, v1, v1);
			}
			// Otherwise, use a straight shuffle of a single input vector. We pass the
			// input vector to both operands to simulate this with a SHUFPS.
			return dag.GetNode(X86ISD.SHUFP, loc, MVT.v4f32, v1, v1, GetV4X86ShuffleImm8ForMask(mask, loc, dag));
		}
		if (subtarget.HasSSE2)
		{
			var zExt = LowerShuffleAsZeroOrAnyExtend(loc, MVT.v4i32, v1, v2, mask, zeroable, subtarget, dag);
			if (zExt.IsValid)
			{
				zExt = dag.GetBitcast(MVT.v4f32, zExt);
				return zExt;
			}
		}
		if (subtarget.HasAVX2)
		{
			let extract = LowerShuffleOfExtractsAsVperm(loc, v1, v2, mask, dag);
			if (extract.IsValid)
				return extract;
		}
		// There are special ways we can lower some single-element blends. However, we
		// have custom ways we can lower more complex single-element blends below that
		// we defer to if both this and BLENDPS fail to match, so restrict this to
		// when the V2 input is targeting element 0 of the mask -- that is the fast
		// case here.
		if ((numV2Elements == 1) && (mask[0] >= 4))
		{
			let v = LowerShuffleAsElementInsertion(loc, MVT.v4f32, v1, v2, mask, zeroable, subtarget, dag);
			if (v.IsValid)
				return v;
		}
		if (subtarget.HasSSE41 && !IsSingleSHUFPSMask(mask))
		{
			// Use INSERTPS if we can complete the shuffle efficiently.
			let v = LowerShuffleAsInsertPS(loc, v1, v2, mask, zeroable, dag);
			if (v.IsValid)
				return v;
			let blendPerm = LowerShuffleAsBlendAndPermute(loc, MVT.v4f32, v1, v2, mask, dag);
			if (blendPerm.IsValid)
				return blendPerm;
		}
		// Use low/high mov instructions. These are only valid in SSE1 because
		// otherwise they are widened to v2f64 and never get here.
		if (!subtarget.HasSSE2)
		{
			if (IsShuffleEquivalent(mask, int32[?](0, 1, 4, 5), v1, v2))
				return dag.GetNode(X86ISD.MOVLHPS, loc, MVT.v4f32, v1, v2);
			if (IsShuffleEquivalent(mask, int32[?](2, 3, 6, 7), v1, v2))
				return dag.GetNode(X86ISD.MOVHLPS, loc, MVT.v4f32, v2, v1);
		}
		// Use dedicated unpack instructions for masks that match their pattern.
		let v = LowerShuffleWithUNPCK(loc, MVT.v4f32, v1, v2, mask, dag);
		if (v.IsValid)
			return v;
		// Otherwise fall back to a SHUFPS lowering strategy.
		return LowerShuffleWithSHUFPS(loc, MVT.v4f32, mask, v1, v2, dag);
	}

	/// Lower 4-lane i32 vector shuffles.
	/// We try to handle these with integer-domain shuffles where we can, but for
	/// blends we use the floating point domain blend instructions.
	static SDValue LowerV4I32Shuffle(SDLoc loc, Span<int32> mask, APInt zeroable, SDValue v1, SDValue v2, X86Subtarget subtarget, SelectionDAG dag)
	{
		var mask;
		// Whenever we can lower this as a zext, that instruction is strictly faster
		// than any alternative. It also allows us to fold memory operands into the
		// shuffle in many cases.
		let zExt = LowerShuffleAsZeroOrAnyExtend(loc, MVT.v4i32, v1, v2, mask, zeroable, subtarget, dag);
		if (zExt.IsValid)
			return zExt;
		int numV2Elements = CountIf(mask, scope (m) => m >= 4);
		// Try to use shift instructions if fast.
		if (subtarget.PreferLowerShuffleAsShift)
		{
			let shift = LowerShuffleAsShift(loc, MVT.v4i32, v1, v2, mask, zeroable, subtarget, dag, true);
			if (shift.IsValid)
				return shift;
			if (numV2Elements == 0)
			{
				let rotate = LowerShuffleAsBitRotate(loc, MVT.v4i32, v1, mask, subtarget, dag);
				if (rotate.IsValid)
					return rotate;
			}
		}
		if (numV2Elements == 0)
		{
			// Try to use broadcast unless the mask only has one non-undef element.
			if (CountIf(mask, scope (m) => (m >= 0) && (m < 4)) > 1)
			{
				let broadcast = LowerShuffleAsBroadcast(loc, MVT.v4i32, v1, v2, mask, subtarget, dag);
				if (broadcast.IsValid)
					return broadcast;
			}
			// Straight shuffle of a single input vector. For everything from SSE2
			// onward this has a single fast instruction with no scary immediates.
			// We coerce the shuffle pattern to be compatible with UNPCK instructions
			// but we aren't actually going to use the UNPCK instruction because doing
			// so prevents folding a load into this instruction or making a copy.
			int32[?] unpackLoMask = .(0, 0, 1, 1);
			int32[?] unpackHiMask = .(2, 2, 3, 3);
			if (!IsSingleElementRepeatedMask(mask))
			{
				if (IsShuffleEquivalent(mask, int32[?](0, 0, 1, 1), v1, v2))
					mask = unpackLoMask;
				else if (IsShuffleEquivalent(mask, int32[?](2, 2, 3, 3), v1, v2))
					mask = unpackHiMask;
			}
			return dag.GetNode(X86ISD.PSHUFD, loc, MVT.v4i32, v1, GetV4X86ShuffleImm8ForMask(mask, loc, dag));
		}
		if (subtarget.HasAVX2)
		{
			let extract = LowerShuffleOfExtractsAsVperm(loc, v1, v2, mask, dag);
			if (extract.IsValid)
				return extract;
		}
		// Try to use shift instructions.
		let shift = LowerShuffleAsShift(loc, MVT.v4i32, v1, v2, mask, zeroable, subtarget, dag, false);
		if (shift.IsValid)
			return shift;
		// There are special ways we can lower some single-element blends.
		if (numV2Elements == 1)
		{
			let v = LowerShuffleAsElementInsertion(loc, MVT.v4i32, v1, v2, mask, zeroable, subtarget, dag);
			if (v.IsValid)
				return v;
		}
		// We have different paths for blend lowering, but they all must use the
		// *exact* same predicate.
		let isBlendSupported = subtarget.HasSSE41;
		if (isBlendSupported)
		{
			let blend = LowerShuffleAsBlend(loc, MVT.v4i32, v1, v2, mask, zeroable, subtarget, dag);
			if (blend.IsValid)
				return blend;
		}
		let masked = LowerShuffleAsBitMask(loc, MVT.v4i32, v1, v2, mask, zeroable, subtarget, dag);
		if (masked.IsValid)
			return masked;
		// Use dedicated unpack instructions for masks that match their pattern.
		let v = LowerShuffleWithUNPCK(loc, MVT.v4i32, v1, v2, mask, dag);
		if (v.IsValid)
			return v;
		// Try to use byte rotation instructions.
		// Its more profitable for pre-SSSE3 to use shuffles/unpacks.
		if (subtarget.HasSSSE3)
		{
			if (subtarget.HasVLX)
			{
				let rotate = LowerShuffleAsVALIGN(loc, MVT.v4i32, v1, v2, mask, zeroable, subtarget, dag);
				if (rotate.IsValid)
					return rotate;
			}
			let rotate = LowerShuffleAsByteRotate(loc, MVT.v4i32, v1, v2, mask, subtarget, dag);
			if (rotate.IsValid)
				return rotate;
		}
		// Assume that a single SHUFPS is faster than an alternative sequence of
		// multiple instructions (even if the CPU has a domain penalty).
		// If some CPU is harmed by the domain switch, we can fix it in a later pass.
		if (!IsSingleSHUFPSMask(mask))
		{
			// If we have direct support for blends, we should lower by decomposing into
			// a permute. That will be faster than the domain cross.
			if (isBlendSupported)
				return LowerShuffleAsDecomposedShuffleMerge(loc, MVT.v4i32, v1, v2, mask, zeroable, subtarget, dag);
			// Try to lower by permuting the inputs into an unpack instruction.
			let unpack = LowerShuffleAsPermuteAndUnpack(loc, MVT.v4i32, v1, v2, mask, subtarget, dag);
			if (unpack.IsValid)
				return unpack;
		}
		// We implement this with SHUFPS because it can blend from two vectors.
		// Because we're going to eventually use SHUFPS, we use SHUFPS even to build
		// up the inputs, bypassing domain shift penalties that we would incur if we
		// directly used PSHUFD on Nehalem and older. For newer chips, this isn't
		// relevant.
		let castV1 = dag.GetBitcast(MVT.v4f32, v1);
		let castV2 = dag.GetBitcast(MVT.v4f32, v2);
		let shufPS = dag.GetVectorShuffle(MVT.v4f32, loc, castV1, castV2, mask);
		return dag.GetBitcast(MVT.v4i32, shufPS);
	}

	/// Lowering of single-input v8i16 shuffles is the cornerstone of SSE2
	/// shuffle lowering, and the most complex part.
	/// The lowering strategy is to try to form pairs of input lanes which are
	/// targeted at the same half of the final vector, and then use a dword shuffle
	/// to place them onto the right half, and finally unpack the paired lanes into
	/// their final position.
	/// The exact breakdown of how to form these dword pairs and align them on the
	/// correct sides is really tricky. See the comments within the function for
	/// more of the details.
	/// This code also handles repeated 128-bit lanes of v8i16 shuffles, but each
	/// lane must shuffle the *exact* same way. In fact, you must pass a v8 Mask to
	/// this routine for it to work correctly. To shuffle a 256-bit or 512-bit i16
	/// vector, form the analogous 128-bit 8-element Mask.
	static SDValue LowerV8I16GeneralSingleInputShuffle(SDLoc loc, MVT type, SDValue v, Span<int32> mask, X86Subtarget subtarget, SelectionDAG dag)
	{
		var v;
		let pshufdvt = MVT.Vector(MVT.i32, type.Count / 2);
		var loMask = mask.Slice(0, 4);
		var hiMask = mask.Slice(4, 4);
		// Attempt to directly match PSHUFLW or PSHUFHW.
		if (IsUndefOrInRange(loMask, 0, 4) && IsSequentialOrUndefInRange(hiMask, 0, 4, 4))
			return dag.GetNode(X86ISD.PSHUFLW, loc, type, v, GetV4X86ShuffleImm8ForMask(loMask, loc, dag));
		if (IsUndefOrInRange(hiMask, 4, 8) && IsSequentialOrUndefInRange(loMask, 0, 4, 0))
		{
			for (int i = 0; i != 4; i++)
				hiMask[i] = (hiMask[i] < 0) ? hiMask[i] : (hiMask[i] - 4);
			return dag.GetNode(X86ISD.PSHUFHW, loc, type, v, GetV4X86ShuffleImm8ForMask(hiMask, loc, dag));
		}
		let loInputs = scope List<int32>();
		CopyIf(loMask, loInputs, scope (m) => m >= 0);
		loInputs.Sort();
		Unique(loInputs);
		let hiInputs = scope List<int32>();
		CopyIf(hiMask, hiInputs, scope (m) => m >= 0);
		hiInputs.Sort();
		Unique(hiInputs);
		int numLToL = CountIf(loInputs, scope (m) => m < 4);
		int numHToL = loInputs.Count - numLToL;
		int numLToH = CountIf(hiInputs, scope (m) => m < 4);
		int numHToH = hiInputs.Count - numLToH;
		let lToLInputs = Span<int32>(loInputs.Ptr, numLToL);
		let lToHInputs = Span<int32>(hiInputs.Ptr, numLToH);
		let hToLInputs = Span<int32>(loInputs.Ptr + numLToL, numHToL);
		let hToHInputs = Span<int32>(hiInputs.Ptr + numLToH, numHToH);
		// If we are shuffling values from one half - check how many different DWORD
		// pairs we need to create. If only 1 or 2 then we can perform this as a
		// PSHUFLW/PSHUFHW + PSHUFD instead of the PSHUFD+PSHUFLW+PSHUFHW chain below.
		SDValue ShuffleDWordPairs(Span<int32> pshufHalfMask, Span<int32> pshufdMask, int shufWOp)
		{
			v = dag.GetNode((.)shufWOp, loc, type, v, GetV4X86ShuffleImm8ForMask(pshufHalfMask, loc, dag));
			v = dag.GetBitcast(pshufdvt, v);
			v = dag.GetNode(X86ISD.PSHUFD, loc, pshufdvt, v, GetV4X86ShuffleImm8ForMask(pshufdMask, loc, dag));
			return dag.GetBitcast(type, v);
		}
		if (((numHToL + numHToH) == 0) || ((numLToL + numLToH) == 0))
		{
			int32[?] pshufdMask = .(-1, -1, -1, -1);
			let dWordPairs = scope List<(int, int)>();
			int dOffset = ((numHToL + numHToH) == 0) ? 0 : 2;
			// Collect the different DWORD pairs.
			for (int dWord = 0; dWord != 4; dWord++)
			{
				var m0 = mask[(2 * dWord) + 0];
				var m1 = mask[(2 * dWord) + 1];
				m0 = (m0 >= 0) ? (m0 % 4) : m0;
				m1 = (m1 >= 0) ? (m1 % 4) : m1;
				if ((m0 < 0) && (m1 < 0))
					continue;
				var match = false;
				let e = dWordPairs.Count;
				for (int j = 0; j < e; j++)
				{
					var dWordPair = ref dWordPairs[j];
					if (((m0 < 0) || IsUndefOrEqual(dWordPair.0, m0)) && ((m1 < 0) || IsUndefOrEqual(dWordPair.1, m1)))
					{
						dWordPair.0 = (m0 >= 0) ? m0 : dWordPair.0;
						dWordPair.1 = (m1 >= 0) ? m1 : dWordPair.1;
						pshufdMask[dWord] = (.)(dOffset + j);
						match = true;
						break;
					}
				}
				if (!match)
				{
					pshufdMask[dWord] = (.)(dOffset + dWordPairs.Count);
					dWordPairs.Add((m0, m1));
				}
			}
			if (dWordPairs.Count <= 2)
			{
				dWordPairs.Resize(2, (-1, -1));
				int32[?] pshufHalfMask = .((.)dWordPairs[0].0, (.)dWordPairs[0].1, (.)dWordPairs[1].0, (.)dWordPairs[1].1);
				// For splat, ensure we widen the PSHUFDMask to allow vXi64 folds.
				if (ShuffleVectorSDNode.IsSplatMask(pshufdMask) && ShuffleVectorSDNode.IsSplatMask(pshufHalfMask))
				{
					let splatIdx = ShuffleVectorSDNode.GetSplatMaskIndex(pshufHalfMask);
					pshufHalfMask = .((.)splatIdx, (.)splatIdx, (.)splatIdx, (.)splatIdx);
					pshufdMask[0] = pshufdMask[2] = (.)(dOffset + 0);
					pshufdMask[1] = pshufdMask[3] = (.)(dOffset + 1);
				}
				if ((numHToL + numHToH) == 0)
					return ShuffleDWordPairs(pshufHalfMask, pshufdMask, X86ISD.PSHUFLW);
				if ((numLToL + numLToH) == 0)
					return ShuffleDWordPairs(pshufHalfMask, pshufdMask, X86ISD.PSHUFHW);
			}
		}
		// Simplify the 1-into-3 and 3-into-1 cases with a single pshufd. For all
		// such inputs we can swap two of the dwords across the half mark and end up
		// with <=2 inputs to each half in each half. Once there, we can fall through
		// to the generic code below. For example:
		// Input: [a, b, c, d, e, f, g, h] -PSHUFD[0,2,1,3]-> [a, b, e, f, c, d, g, h]
		// Mask:  [0, 1, 2, 7, 4, 5, 6, 3] -----------------> [0, 1, 4, 7, 2, 3, 6, 5]
		// However in some very rare cases we have a 1-into-3 or 3-into-1 on one half
		// and an existing 2-into-2 on the other half. In this case we may have to
		// pre-shuffle the 2-into-2 half to avoid turning it into a 3-into-1 or
		// 1-into-3 which could cause us to cycle endlessly fixing each side in turn.
		// Fortunately, we don't have to handle anything but a 2-into-2 pattern
		// because any other situation (including a 3-into-1 or 1-into-3 in the other
		// half than the one we target for fixing) will be fixed when we re-enter this
		// path. We will also combine away any sequence of PSHUFD instructions that
		// result into a single instruction. Here is an example of the tricky case:
		// Input: [a, b, c, d, e, f, g, h] -PSHUFD[0,2,1,3]-> [a, b, e, f, c, d, g, h]
		// Mask:  [3, 7, 1, 0, 2, 7, 3, 5] -THIS-IS-BAD!!!!-> [5, 7, 1, 0, 4, 7, 5, 3]
		// This now has a 1-into-3 in the high half! Instead, we do two shuffles:
		// Input: [a, b, c, d, e, f, g, h] PSHUFHW[0,2,1,3]-> [a, b, c, d, e, g, f, h]
		// Mask:  [3, 7, 1, 0, 2, 7, 3, 5] -----------------> [3, 7, 1, 0, 2, 7, 3, 6]
		// Input: [a, b, c, d, e, g, f, h] -PSHUFD[0,2,1,3]-> [a, b, e, g, c, d, f, h]
		// Mask:  [3, 7, 1, 0, 2, 7, 3, 6] -----------------> [5, 7, 1, 0, 4, 7, 5, 6]
		// The result is fine to be handled by the generic logic.
		SDValue BalanceSides(Span<int32> aToAInputs, Span<int32> bToAInputs, Span<int32> bToBInputs, Span<int32> aToBInputs, int aOffset, int bOffset)
		{
			var aToBInputs;
			var bToBInputs;
			let threeAInputs = aToAInputs.Count == 3;
			// Compute the index of dword with only one word among the three inputs in
			// a half by taking the sum of the half with three inputs and subtracting
			// the sum of the actual three inputs. The difference is the remaining
			// slot.
			int adWord = 0;
			int bdWord = 0;
			int tripleInputOffset = threeAInputs ? aOffset : bOffset;
			let tripleInputs = threeAInputs ? aToAInputs : bToAInputs;
			int oneInput = threeAInputs ? bToAInputs[0] : aToAInputs[0];
			int tripleInputSum = (((0 + 1) + 2) + 3) + (4 * tripleInputOffset);
			int tripleNonInputIdx = tripleInputSum - Sum(tripleInputs);
			// We use xor with one to compute the adjacent DWord to whichever one the
			// OneInput is in.
			let tripleDWord = tripleNonInputIdx / 2;
			let oneInputDWord = (oneInput / 2) ^ 1;
			adWord = threeAInputs ? tripleDWord : oneInputDWord;
			bdWord = threeAInputs ? oneInputDWord : tripleDWord;
			// Check for one tricky case: We're fixing a 3<-1 or a 1<-3 shuffle for AToA
			// and BToA inputs. If there is also such a problem with the BToB and AToB
			// inputs, we don't try to fix it necessarily -- we'll recurse and see it in
			// the next pass. However, if we have a 2<-2 in the BToB and AToB inputs, it
			// is essential that we don't *create* a 3<-1 as then we might oscillate.
			if ((bToBInputs.Count == 2) && (aToBInputs.Count == 2))
			{
				// Compute how many inputs will be flipped by swapping these DWords. We
				// need
				// to balance this to ensure we don't form a 3-1 shuffle in the other
				// half.
				int numFlippedAToBInputs = Count(aToBInputs, 2 * adWord) + Count(aToBInputs, (2 * adWord) + 1);
				int numFlippedBToBInputs = Count(bToBInputs, 2 * bdWord) + Count(bToBInputs, (2 * bdWord) + 1);
				if (((numFlippedAToBInputs == 1) && ((numFlippedBToBInputs == 0) || (numFlippedBToBInputs == 2))) || ((numFlippedBToBInputs == 1) &&
					((numFlippedAToBInputs == 0) || (numFlippedAToBInputs == 2))))
				{
					// We choose whether to fix the A half or B half based on whether that
					// half has zero flipped inputs. At zero, we may not be able to fix it
					// with that half. We also bias towards fixing the B half because that
					// will more commonly be the high half, and we have to bias one way.
					SDValue FixFlippedInputs(SDValue v, int pinnedIdx, int dWord, Span<int32> inputs)
					{
						int fixIdx = pinnedIdx ^ 1;
						// The adjacent slot to the pinned slot.
						let isFixIdxInput = Contains(inputs, pinnedIdx ^ 1);
						// Determine whether the free index is in the flipped dword or the
						// unflipped dword based on where the pinned index is. We use this bit
						// in an xor to conditionally select the adjacent dword.
						int fixFreeIdx = 2 * (dWord ^ BitIf((pinnedIdx / 2) == dWord, 0));
						let isFixFreeIdxInput = Contains(inputs, fixFreeIdx);
						if (isFixIdxInput == isFixFreeIdxInput)
							fixFreeIdx += 1;
						int32[?] pshufHalfMask = .(0, 1, 2, 3);
						pshufHalfMask[fixFreeIdx % 4] = (.)(fixIdx % 4);
						pshufHalfMask[fixIdx % 4] = (.)(fixFreeIdx % 4);
						let result = dag.GetNode((fixIdx < 4) ? X86ISD.PSHUFLW : X86ISD.PSHUFHW, loc, MVT.Vector(MVT.i16, v.Bits / 16), v, GetV4X86ShuffleImm8ForMask(pshufHalfMask,
							loc, dag));
						for (var m in ref mask)
						{
							if ((m >= 0) && (m == fixIdx))
								m = (.)fixFreeIdx;
							else if ((m >= 0) && (m == fixFreeIdx))
								m = (.)fixIdx;
						}
						return result;
					}
					if (numFlippedBToBInputs != 0)
					{
						int bPinnedIdx = (bToAInputs.Count == 3) ? tripleNonInputIdx : oneInput;
						v = FixFlippedInputs(v, bPinnedIdx, bdWord, bToBInputs);
					}
					else
					{
						int aPinnedIdx = threeAInputs ? tripleNonInputIdx : oneInput;
						v = FixFlippedInputs(v, aPinnedIdx, adWord, aToBInputs);
					}
				}
			}
			int32[?] pshufdMask = .(0, 1, 2, 3);
			pshufdMask[adWord] = (.)bdWord;
			pshufdMask[bdWord] = (.)adWord;
			v = dag.GetBitcast(type, dag.GetNode(X86ISD.PSHUFD, loc, pshufdvt, dag.GetBitcast(pshufdvt, v), GetV4X86ShuffleImm8ForMask(pshufdMask, loc, dag)));
			// Adjust the mask to match the new locations of A and B.
			for (var m in ref mask)
			{
				if ((m >= 0) && ((m / 2) == adWord))
					m = (.)((2 * bdWord) + (m % 2));
				else if ((m >= 0) && ((m / 2) == bdWord))
					m = (.)((2 * adWord) + (m % 2));
			}
			// Recurse back into this routine to re-compute state now that this isn't
			// a 3 and 1 problem.
			return LowerV8I16GeneralSingleInputShuffle(loc, type, v, mask, subtarget, dag);
		}
		if (((numLToL == 3) && (numHToL == 1)) || ((numLToL == 1) && (numHToL == 3)))
			return BalanceSides(lToLInputs, hToLInputs, hToHInputs, lToHInputs, 0, 4);
		if (((numHToH == 3) && (numLToH == 1)) || ((numHToH == 1) && (numLToH == 3)))
			return BalanceSides(hToHInputs, lToHInputs, lToLInputs, hToLInputs, 4, 0);
		// At this point there are at most two inputs to the low and high halves from
		// each half. That means the inputs can always be grouped into dwords and
		// those dwords can then be moved to the correct half with a dword shuffle.
		// We use at most one low and one high word shuffle to collect these paired
		// inputs into dwords, and finally a dword shuffle to place them.
		int32[?] pshuflMask = .(-1, -1, -1, -1);
		int32[?] pshufhMask = .(-1, -1, -1, -1);
		int32[?] pshufdMask = .(-1, -1, -1, -1);
		// First fix the masks for all the inputs that are staying in their
		// original halves. This will then dictate the targets of the cross-half
		// shuffles.
		void FixInPlaceInputs(Span<int32> inPlaceInputs, Span<int32> incomingInputs, Span<int32> sourceHalfMask, Span<int32> halfMask, int halfOffset)
		{
			var halfMask;
			if (inPlaceInputs.IsEmpty)
				return;
			if (inPlaceInputs.Count == 1)
			{
				sourceHalfMask[inPlaceInputs[0] - halfOffset] = (.)(inPlaceInputs[0] - halfOffset);
				pshufdMask[inPlaceInputs[0] / 2] = inPlaceInputs[0] / 2;
				return;
			}
			if (incomingInputs.IsEmpty)
			{
				// Just fix all of the in place inputs.
				for (let input in inPlaceInputs)
				{
					sourceHalfMask[input - halfOffset] = (.)(input - halfOffset);
					pshufdMask[input / 2] = input / 2;
				}
				return;
			}
			sourceHalfMask[inPlaceInputs[0] - halfOffset] = (.)(inPlaceInputs[0] - halfOffset);
			// Put the second input next to the first so that they are packed into
			// a dword. We find the adjacent index by toggling the low bit.
			int adjIndex = inPlaceInputs[0] ^ 1;
			sourceHalfMask[adjIndex - halfOffset] = (.)(inPlaceInputs[1] - halfOffset);
			Replace(halfMask, inPlaceInputs[1], adjIndex);
			pshufdMask[adjIndex / 2] = (.)(adjIndex / 2);
		}
		FixInPlaceInputs(lToLInputs, hToLInputs, pshuflMask, loMask, 0);
		FixInPlaceInputs(hToHInputs, lToHInputs, pshufhMask, hiMask, 4);
		// Now gather the cross-half inputs and place them into a free dword of
		// their target half.
		// FIXME: This operation could almost certainly be simplified dramatically to
		// look more like the 3-1 fixing operation.
		void MoveInputsToRightHalf(Span<int32> incomingInputs, Span<int32> existingInputs, Span<int32> sourceHalfMask, Span<int32> halfMask, Span<int32> finalSourceHalfMask, int sourceOffset, int destOffset)
		{
			var halfMask;
			var sourceHalfMask;
			bool IsWordClobbered(Span<int32> sourceHalfMask, int word) => (sourceHalfMask[word] >= 0) && (sourceHalfMask[word] != word);
			bool IsDWordClobbered(Span<int32> sourceHalfMask, int word)
			{
				int lowWord = word & ~1;
				int highWord = word | 1;
				return IsWordClobbered(sourceHalfMask, lowWord) || IsWordClobbered(sourceHalfMask, highWord);
			}
			if (incomingInputs.IsEmpty)
				return;
			if (existingInputs.IsEmpty)
			{
				// Map any dwords with inputs from them into the right half.
				for (var input in incomingInputs)
				{
					// If the source half mask maps over the inputs, turn those into
					// swaps and use the swapped lane.
					if (IsWordClobbered(sourceHalfMask, input - sourceOffset))
					{
						if (sourceHalfMask[sourceHalfMask[input - sourceOffset]] < 0)
						{
							sourceHalfMask[sourceHalfMask[input - sourceOffset]] = (.)(input - sourceOffset);
							// We have to swap the uses in our half mask in one sweep.
							for (var m in ref halfMask)
							{
								if (m == (sourceHalfMask[input - sourceOffset] + sourceOffset))
									m = input;
								else if (m == input)
									m = (.)(sourceHalfMask[input - sourceOffset] + sourceOffset);
							}
						}
						else
						{
						}
						// Note that this correctly re-maps both when we do a swap and when
						// we observe the other side of the swap above. We rely on that to
						// avoid swapping the members of the input list directly.
						input = (.)(sourceHalfMask[input - sourceOffset] + sourceOffset);
					}
					// Map the input's dword into the correct half.
					if (pshufdMask[((input - sourceOffset) + destOffset) / 2] < 0)
						pshufdMask[((input - sourceOffset) + destOffset) / 2] = input / 2;
					else
					{
					}
				}
				// And just directly shift any other-half mask elements to be same-half
				// as we will have mirrored the dword containing the element into the
				// same position within that half.
				for (var m in ref halfMask)
				{
					if ((m >= sourceOffset) && (m < (sourceOffset + 4)))
						m = (.)((m - sourceOffset) + destOffset);
				}
				return;
			}
			// Ensure we have the input in a viable dword of its current half. This
			// is particularly tricky because the original position may be clobbered
			// by inputs being moved and *staying* in that half.
			if (incomingInputs.Count == 1)
			{
				if (IsWordClobbered(sourceHalfMask, incomingInputs[0] - sourceOffset))
				{
					int inputFixed = FindIf(sourceHalfMask, scope (m) => m == -1) + sourceOffset;
					sourceHalfMask[inputFixed - sourceOffset] = (.)(incomingInputs[0] - sourceOffset);
					Replace(halfMask, incomingInputs[0], inputFixed);
					incomingInputs[0] = (.)inputFixed;
				}
			}
			else if (incomingInputs.Count == 2)
			{
				if (((incomingInputs[0] / 2) != (incomingInputs[1] / 2)) || IsDWordClobbered(sourceHalfMask, incomingInputs[0] - sourceOffset))
				{
					// We have two non-adjacent or clobbered inputs we need to extract from
					// the source half. To do this, we need to map them into some adjacent
					// dword slot in the source mask.
					int32[?] inputsFixed = .((.)(incomingInputs[0] - sourceOffset), (.)(incomingInputs[1] - sourceOffset));
					// If there is a free slot in the source half mask adjacent to one of
					// the inputs, place the other input in it. We use (Index XOR 1) to
					// compute an adjacent index.
					if (!IsWordClobbered(sourceHalfMask, inputsFixed[0]) && (sourceHalfMask[inputsFixed[0] ^ 1] < 0))
					{
						sourceHalfMask[inputsFixed[0]] = inputsFixed[0];
						sourceHalfMask[inputsFixed[0] ^ 1] = inputsFixed[1];
						inputsFixed[1] = inputsFixed[0] ^ 1;
					}
					else if (!IsWordClobbered(sourceHalfMask, inputsFixed[1]) && (sourceHalfMask[inputsFixed[1] ^ 1] < 0))
					{
						sourceHalfMask[inputsFixed[1]] = inputsFixed[1];
						sourceHalfMask[inputsFixed[1] ^ 1] = inputsFixed[0];
						inputsFixed[0] = inputsFixed[1] ^ 1;
					}
					else if ((sourceHalfMask[2 * ((inputsFixed[0] / 2) ^ 1)] < 0) && (sourceHalfMask[(2 * ((inputsFixed[0] / 2) ^ 1)) + 1] < 0))
					{
						// The two inputs are in the same DWord but it is clobbered and the
						// adjacent DWord isn't used at all. Move both inputs to the free
						// slot.
						sourceHalfMask[2 * ((inputsFixed[0] / 2) ^ 1)] = inputsFixed[0];
						sourceHalfMask[(2 * ((inputsFixed[0] / 2) ^ 1)) + 1] = inputsFixed[1];
						inputsFixed[0] = 2 * ((inputsFixed[0] / 2) ^ 1);
						inputsFixed[1] = (2 * ((inputsFixed[0] / 2) ^ 1)) + 1;
					}
					else
					{
						// The only way we hit this point is if there is no clobbering
						// (because there are no off-half inputs to this half) and there is no
						// free slot adjacent to one of the inputs. In this case, we have to
						// swap an input with a non-input.
						for (int i = 0; i < 4; i++)
						{
						}
						sourceHalfMask[inputsFixed[0] ^ 1] = inputsFixed[1];
						sourceHalfMask[inputsFixed[1]] = inputsFixed[0] ^ 1;
						// We also have to update the final source mask in this case because
						// it may need to undo the above swap.
						for (var m in ref finalSourceHalfMask)
						{
							if (m == ((inputsFixed[0] ^ 1) + sourceOffset))
								m = (.)(inputsFixed[1] + sourceOffset);
							else if (m == (inputsFixed[1] + sourceOffset))
								m = (.)((inputsFixed[0] ^ 1) + sourceOffset);
						}
						inputsFixed[1] = inputsFixed[0] ^ 1;
					}
					// Point everything at the fixed inputs.
					for (var m in ref halfMask)
					{
						if (m == incomingInputs[0])
							m = (.)(inputsFixed[0] + sourceOffset);
						else if (m == incomingInputs[1])
							m = (.)(inputsFixed[1] + sourceOffset);
					}
					incomingInputs[0] = (.)(inputsFixed[0] + sourceOffset);
					incomingInputs[1] = (.)(inputsFixed[1] + sourceOffset);
				}
			}
			else
				Runtime.FatalError("Unhandled input size!");
			// Now hoist the DWord down to the right half.
			int freeDWord = ((pshufdMask[destOffset / 2] < 0) ? 0 : 1) + (destOffset / 2);
			pshufdMask[freeDWord] = incomingInputs[0] / 2;
			for (var m in ref halfMask)
			{
				for (let input in incomingInputs)
				{
					if (m == input)
						m = (.)((freeDWord * 2) + (input % 2));
				}
			}
		}
		MoveInputsToRightHalf(hToLInputs, lToLInputs, pshufhMask, loMask, hiMask, 4, 0);
		MoveInputsToRightHalf(lToHInputs, hToHInputs, pshuflMask, hiMask, loMask, 0, 4);
		// Now enact all the shuffles we've computed to move the inputs into their
		// target half.
		if (!IsNoopShuffleMask(pshuflMask))
			v = dag.GetNode(X86ISD.PSHUFLW, loc, type, v, GetV4X86ShuffleImm8ForMask(pshuflMask, loc, dag));
		if (!IsNoopShuffleMask(pshufhMask))
			v = dag.GetNode(X86ISD.PSHUFHW, loc, type, v, GetV4X86ShuffleImm8ForMask(pshufhMask, loc, dag));
		if (!IsNoopShuffleMask(pshufdMask))
			v = dag.GetBitcast(type, dag.GetNode(X86ISD.PSHUFD, loc, pshufdvt, dag.GetBitcast(pshufdvt, v), GetV4X86ShuffleImm8ForMask(pshufdMask, loc, dag)));
		// At this point, each half should contain all its inputs, and we can then
		// just shuffle them into their final position.
		// Do a half shuffle for the low mask.
		if (!IsNoopShuffleMask(loMask))
			v = dag.GetNode(X86ISD.PSHUFLW, loc, type, v, GetV4X86ShuffleImm8ForMask(loMask, loc, dag));
		// Do a half shuffle with the high mask after shifting its values down.
		for (var m in ref hiMask)
		{
			if (m >= 0)
				m -= 4;
		}
		if (!IsNoopShuffleMask(hiMask))
			v = dag.GetNode(X86ISD.PSHUFHW, loc, type, v, GetV4X86ShuffleImm8ForMask(hiMask, loc, dag));
		return v;
	}

	/// Helper to form a PSHUFB-based shuffle+blend, opportunistically avoiding the
	/// blend if only one input is used.
	static SDValue LowerShuffleAsBlendOfPSHUFBs(SDLoc loc, MVT type, SDValue v1, SDValue v2, Span<int32> mask, APInt zeroable, SelectionDAG dag,
		ref bool v1InUse, ref bool v2InUse)
	{
		var v1;
		var v2;
		int numBytes = type.Bits / 8;
		let size = mask.Count;
		int scale = numBytes / size;
		let v1Mask = scope List<SDValue>()..Resize(numBytes, dag.GetUndef(MVT.i8));
		let v2Mask = scope List<SDValue>()..Resize(numBytes, dag.GetUndef(MVT.i8));
		v1InUse = false;
		v2InUse = false;
		for (int i = 0; i < numBytes; i++)
		{
			let m = mask[i / scale];
			if (m < 0)
				continue;
			int zeroMask = 0x80;
			int v1Idx = (m < size) ? ((m * scale) + (i % scale)) : zeroMask;
			int v2Idx = (m < size) ? zeroMask : (((m - size) * scale) + (i % scale));
			if (zeroable[i / scale])
				v1Idx = v2Idx = zeroMask;
			v1Mask[i] = dag.GetConstant((uint64)v1Idx, loc, MVT.i8);
			v2Mask[i] = dag.GetConstant((uint64)v2Idx, loc, MVT.i8);
			v1InUse |= zeroMask != v1Idx;
			v2InUse |= zeroMask != v2Idx;
		}
		let shufVT = MVT.Vector(MVT.i8, numBytes);
		if (v1InUse)
			v1 = dag.GetNode(X86ISD.PSHUFB, loc, shufVT, dag.GetBitcast(shufVT, v1), dag.GetBuildVector(shufVT, loc, v1Mask));
		if (v2InUse)
			v2 = dag.GetNode(X86ISD.PSHUFB, loc, shufVT, dag.GetBitcast(shufVT, v2), dag.GetBuildVector(shufVT, loc, v2Mask));
		// If we need shuffled inputs from both, blend the two.
		SDValue v = default;
		if (v1InUse && v2InUse)
			v = dag.GetNode(ISD.OR, loc, shufVT, v1, v2);
		else
			v = v1InUse ? v1 : v2;
		// Cast the result back to the correct type.
		return dag.GetBitcast(type, v);
	}

	/// Generic lowering of 8-lane i16 shuffles.
	/// This handles both single-input shuffles and combined shuffle/blends with
	/// two inputs. The single input shuffles are immediately delegated to
	/// a dedicated lowering routine.
	/// The blends are lowered in one of three fundamental ways. If there are few
	/// enough inputs, it delegates to a basic UNPCK-based strategy. If the shuffle
	/// of the input is significantly cheaper when lowered as an interleaving of
	/// the two inputs, try to interleave them. Otherwise, blend the low and high
	/// halves of the inputs separately (making them have relatively few inputs)
	/// and then concatenate them.
	static SDValue LowerV8I16Shuffle(SDLoc loc, Span<int32> mask, APInt zeroable, SDValue v1, SDValue v2, X86Subtarget subtarget, SelectionDAG dag)
	{
		var v1;
		var v2;
		// Whenever we can lower this as a zext, that instruction is strictly faster
		// than any alternative.
		let zExt = LowerShuffleAsZeroOrAnyExtend(loc, MVT.v8i16, v1, v2, mask, zeroable, subtarget, dag);
		if (zExt.IsValid)
			return zExt;
		// Try to use lower using a truncation.
		let v = LowerShuffleWithVPMOV(loc, MVT.v8i16, v1, v2, mask, zeroable, subtarget, dag);
		if (v.IsValid)
			return v;
		int numV2Inputs = CountIf(mask, scope (m) => m >= 8);
		if (numV2Inputs == 0)
		{
			// Try to use shift instructions.
			let shift = LowerShuffleAsShift(loc, MVT.v8i16, v1, v1, mask, zeroable, subtarget, dag, false);
			if (shift.IsValid)
				return shift;
			// Check for being able to broadcast a single element.
			let broadcast = LowerShuffleAsBroadcast(loc, MVT.v8i16, v1, v2, mask, subtarget, dag);
			if (broadcast.IsValid)
				return broadcast;
			// Try to use bit rotation instructions.
			let rotate = LowerShuffleAsBitRotate(loc, MVT.v8i16, v1, mask, subtarget, dag);
			if (rotate.IsValid)
				return rotate;
			// Use dedicated unpack instructions for masks that match their pattern.
			let v = LowerShuffleWithUNPCK(loc, MVT.v8i16, v1, v2, mask, dag);
			if (v.IsValid)
				return v;
			// Use dedicated pack instructions for masks that match their pattern.
			let v = LowerShuffleWithPACK(loc, MVT.v8i16, v1, v2, mask, subtarget, dag);
			if (v.IsValid)
				return v;
			// Try to use byte rotation instructions.
			let rotate = LowerShuffleAsByteRotate(loc, MVT.v8i16, v1, v1, mask, subtarget, dag);
			if (rotate.IsValid)
				return rotate;
			// Make a copy of the mask so it can be modified.
			let mutableMask = scope List<int32>(mask);
			return LowerV8I16GeneralSingleInputShuffle(loc, MVT.v8i16, v1, mutableMask, subtarget, dag);
		}
		// Try to use shift instructions.
		let shift = LowerShuffleAsShift(loc, MVT.v8i16, v1, v2, mask, zeroable, subtarget, dag, false);
		if (shift.IsValid)
			return shift;
		// See if we can use SSE4A Extraction / Insertion.
		if (subtarget.HasSSE4A)
		{
			let v = LowerShuffleWithSSE4A(loc, MVT.v8i16, v1, v2, mask, zeroable, dag);
			if (v.IsValid)
				return v;
		}
		// There are special ways we can lower some single-element blends.
		if (numV2Inputs == 1)
		{
			let v = LowerShuffleAsElementInsertion(loc, MVT.v8i16, v1, v2, mask, zeroable, subtarget, dag);
			if (v.IsValid)
				return v;
		}
		// We have different paths for blend lowering, but they all must use the
		// *exact* same predicate.
		let isBlendSupported = subtarget.HasSSE41;
		if (isBlendSupported)
		{
			let blend = LowerShuffleAsBlend(loc, MVT.v8i16, v1, v2, mask, zeroable, subtarget, dag);
			if (blend.IsValid)
				return blend;
		}
		let masked = LowerShuffleAsBitMask(loc, MVT.v8i16, v1, v2, mask, zeroable, subtarget, dag);
		if (masked.IsValid)
			return masked;
		// Use dedicated unpack instructions for masks that match their pattern.
		let v = LowerShuffleWithUNPCK(loc, MVT.v8i16, v1, v2, mask, dag);
		if (v.IsValid)
			return v;
		// Use dedicated pack instructions for masks that match their pattern.
		let v = LowerShuffleWithPACK(loc, MVT.v8i16, v1, v2, mask, subtarget, dag);
		if (v.IsValid)
			return v;
		// Try to use lower using a truncation.
		let v = LowerShuffleAsVTRUNC(loc, MVT.v8i16, v1, v2, mask, zeroable, subtarget, dag);
		if (v.IsValid)
			return v;
		// Try to use byte rotation instructions.
		let rotate = LowerShuffleAsByteRotate(loc, MVT.v8i16, v1, v2, mask, subtarget, dag);
		if (rotate.IsValid)
			return rotate;
		let bitBlend = LowerShuffleAsBitBlend(loc, MVT.v8i16, v1, v2, mask, dag);
		if (bitBlend.IsValid)
			return bitBlend;
		// Try to use byte shift instructions to mask.
		let v = LowerShuffleAsByteShiftMask(loc, MVT.v8i16, v1, v2, mask, zeroable, subtarget, dag);
		if (v.IsValid)
			return v;
		// Attempt to lower using compaction, SSE41 is necessary for PACKUSDW.
		let numEvenDrops = CanLowerByDroppingElements(mask, true, false);
		if (((numEvenDrops == 1) || ((numEvenDrops == 2) && subtarget.HasSSE41)) && !subtarget.HasVLX)
		{
			// Check if this is part of a 256-bit vector truncation.
			int32 packOpc = 0;
			if ((numEvenDrops == 2) && subtarget.HasAVX2 && (SDPattern.PeekThroughBitcasts(v1).Opcode == ISD.EXTRACT_SUBVECTOR) &&
				(SDPattern.PeekThroughBitcasts(v2).Opcode == ISD.EXTRACT_SUBVECTOR))
			{
				var v1v2 = ConcatSubVectors(v1, v2, dag, loc);
				v1v2 = dag.GetNode(X86ISD.BLENDI, loc, MVT.v16i16, v1v2, GetZeroVector(MVT.v16i16, subtarget, dag, loc), dag.GetTargetConstant(0xEE, loc, MVT.i8));
				v1v2 = dag.GetBitcast(MVT.v8i32, v1v2);
				v1 = Extract128BitVector(v1v2, 0, dag, loc);
				v2 = Extract128BitVector(v1v2, 4, dag, loc);
				packOpc = X86ISD.PACKUS;
			}
			else if (subtarget.HasSSE41)
			{
				let dWordClearOps = scope List<SDValue>()..Resize(4, dag.GetConstant(0, loc, MVT.i32));
				for (int i = 0; i != 4; i += 1 << (numEvenDrops - 1))
					dWordClearOps[i] = dag.GetConstant(0xFFFF, loc, MVT.i32);
				let dWordClearMask = dag.GetBuildVector(MVT.v4i32, loc, dWordClearOps);
				v1 = dag.GetNode(ISD.AND, loc, MVT.v4i32, dag.GetBitcast(MVT.v4i32, v1), dWordClearMask);
				v2 = dag.GetNode(ISD.AND, loc, MVT.v4i32, dag.GetBitcast(MVT.v4i32, v2), dWordClearMask);
				packOpc = X86ISD.PACKUS;
			}
			else if (!subtarget.HasSSSE3)
			{
				let shAmt = dag.GetTargetConstant(16, loc, MVT.i8);
				v1 = dag.GetBitcast(MVT.v4i32, v1);
				v2 = dag.GetBitcast(MVT.v4i32, v2);
				v1 = dag.GetNode(X86ISD.VSHLI, loc, MVT.v4i32, v1, shAmt);
				v2 = dag.GetNode(X86ISD.VSHLI, loc, MVT.v4i32, v2, shAmt);
				v1 = dag.GetNode(X86ISD.VSRAI, loc, MVT.v4i32, v1, shAmt);
				v2 = dag.GetNode(X86ISD.VSRAI, loc, MVT.v4i32, v2, shAmt);
				packOpc = X86ISD.PACKSS;
			}
			if (packOpc != 0)
			{
				// Now pack things back together.
				var result = dag.GetNode(packOpc, loc, MVT.v8i16, v1, v2);
				if (numEvenDrops == 2)
				{
					result = dag.GetBitcast(MVT.v4i32, result);
					result = dag.GetNode(packOpc, loc, MVT.v8i16, result, result);
				}
				return result;
			}
		}
		// When compacting odd (upper) elements, use PACKSS pre-SSE41.
		let numOddDrops = CanLowerByDroppingElements(mask, false, false);
		if (numOddDrops == 1)
		{
			let hasSSE41 = subtarget.HasSSE41;
			v1 = dag.GetNode(hasSSE41 ? X86ISD.VSRLI : X86ISD.VSRAI, loc, MVT.v4i32, dag.GetBitcast(MVT.v4i32, v1), dag.GetTargetConstant(16, loc, MVT.i8));
			v2 = dag.GetNode(hasSSE41 ? X86ISD.VSRLI : X86ISD.VSRAI, loc, MVT.v4i32, dag.GetBitcast(MVT.v4i32, v2), dag.GetTargetConstant(16, loc, MVT.i8));
			return dag.GetNode(hasSSE41 ? X86ISD.PACKUS : X86ISD.PACKSS, loc, MVT.v8i16, v1, v2);
		}
		// Try to lower by permuting the inputs into an unpack instruction.
		let unpack = LowerShuffleAsPermuteAndUnpack(loc, MVT.v8i16, v1, v2, mask, subtarget, dag);
		if (unpack.IsValid)
			return unpack;
		// If we can't directly blend but can use PSHUFB, that will be better as it
		// can both shuffle and set up the inefficient blend.
		if (!isBlendSupported && subtarget.HasSSSE3)
		{
			bool v1InUse = false;
			bool v2InUse = false;
			return LowerShuffleAsBlendOfPSHUFBs(loc, MVT.v8i16, v1, v2, mask, zeroable, dag, ref v1InUse, ref v2InUse);
		}
		// We can always bit-blend if we have to so the fallback strategy is to
		// decompose into single-input permutes and blends/unpacks.
		return LowerShuffleAsDecomposedShuffleMerge(loc, MVT.v8i16, v1, v2, mask, zeroable, subtarget, dag);
	}

	/// Lower 8-lane 16-bit floating point shuffles.
	static SDValue LowerV8F16Shuffle(SDLoc loc, Span<int32> mask, APInt zeroable, SDValue v1, SDValue v2, X86Subtarget subtarget, SelectionDAG dag)
	{
		var v1;
		var v2;
		int numV2Elements = CountIf(mask, scope (m) => m >= 8);
		if (subtarget.HasFP16)
		{
			if (numV2Elements == 0)
			{
				// Check for being able to broadcast a single element.
				let broadcast = LowerShuffleAsBroadcast(loc, MVT.v8f16, v1, v2, mask, subtarget, dag);
				if (broadcast.IsValid)
					return broadcast;
			}
			if ((numV2Elements == 1) && (mask[0] >= 8))
			{
				let v = LowerShuffleAsElementInsertion(loc, MVT.v8f16, v1, v2, mask, zeroable, subtarget, dag);
				if (v.IsValid)
					return v;
			}
		}
		v1 = dag.GetBitcast(MVT.v8i16, v1);
		v2 = dag.GetBitcast(MVT.v8i16, v2);
		return dag.GetBitcast(MVT.v8f16, dag.GetVectorShuffle(MVT.v8i16, loc, v1, v2, mask));
	}

	/// Lowers unary/binary shuffle as VPERMV/VPERMV3, for non-VLX targets,
	/// sub-512-bit shuffles are padded to 512-bits for the shuffle and then
	/// the active subvector is extracted.
	static SDValue LowerShuffleWithPERMV(SDLoc loc, MVT type, Span<int32> originalMask, SDValue v1, SDValue v2, X86Subtarget subtarget, SelectionDAG dag)
	{
		var v1;
		var v2;
		// Commute binary inputs so V2 is a load to simplify VPERMI2/T2 folds.
		let mask = scope List<int32>(originalMask);
		if (!v2.IsUndef && IsShuffleFoldableLoad(v1) && !IsShuffleFoldableLoad(v2))
		{
			ShuffleVectorSDNode.CommuteMask(mask);
			Swap!(v1, v2);
		}
		let maskVT = type.ChangeTypeToInteger();
		SDValue maskNode = default;
		var shuffleVT = type;
		if (!type.Is512BitVector && !subtarget.HasVLX)
		{
			v1 = WidenSubVector(v1, false, subtarget, dag, loc, 512);
			v2 = WidenSubVector(v2, false, subtarget, dag, loc, 512);
			shuffleVT = v1.SimpleType;
			// Adjust mask to correct indices for the second input.
			let numElts = type.Count;
			int scale = 512 / type.Bits;
			let adjustedMask = scope List<int32>(mask);
			for (var m in ref adjustedMask)
			{
				if (numElts <= m)
					m += (.)((scale - 1) * numElts);
			}
			maskNode = GetConstVector(adjustedMask, maskVT, dag, loc, true);
			maskNode = WidenSubVector(maskNode, false, subtarget, dag, loc, 512);
		}
		else
			maskNode = GetConstVector(mask, maskVT, dag, loc, true);
		SDValue result = default;
		if (v2.IsUndef)
			result = dag.GetNode(X86ISD.VPERMV, loc, shuffleVT, maskNode, v1);
		else
			result = dag.GetNode(X86ISD.VPERMV3, loc, shuffleVT, v1, maskNode, v2);
		if (type != shuffleVT)
			result = ExtractSubVector(result, 0, dag, loc, type.Bits);
		return result;
	}

	/// Generic lowering of v16i8 shuffles.
	/// This is a hybrid strategy to lower v16i8 vectors. It first attempts to
	/// detect any complexity reducing interleaving. If that doesn't help, it uses
	/// UNPCK to spread the i8 elements across two i16-element vectors, and uses
	/// the existing lowering for v8i16 blends on each half, finally PACK-ing them
	/// back together.
	static SDValue LowerV16I8Shuffle(SDLoc loc, Span<int32> mask, APInt zeroable, SDValue v1, SDValue v2, X86Subtarget subtarget, SelectionDAG dag)
	{
		var v1;
		var v2;
		// Try to use shift instructions.
		let shift = LowerShuffleAsShift(loc, MVT.v16i8, v1, v2, mask, zeroable, subtarget, dag, false);
		if (shift.IsValid)
			return shift;
		// Try to use byte rotation instructions.
		let rotate = LowerShuffleAsByteRotate(loc, MVT.v16i8, v1, v2, mask, subtarget, dag);
		if (rotate.IsValid)
			return rotate;
		// Use dedicated pack instructions for masks that match their pattern.
		let v = LowerShuffleWithPACK(loc, MVT.v16i8, v1, v2, mask, subtarget, dag);
		if (v.IsValid)
			return v;
		// Try to use a zext lowering.
		let zExt = LowerShuffleAsZeroOrAnyExtend(loc, MVT.v16i8, v1, v2, mask, zeroable, subtarget, dag);
		if (zExt.IsValid)
			return zExt;
		// Try to use lower using a truncation.
		let v = LowerShuffleWithVPMOV(loc, MVT.v16i8, v1, v2, mask, zeroable, subtarget, dag);
		if (v.IsValid)
			return v;
		let v = LowerShuffleAsVTRUNC(loc, MVT.v16i8, v1, v2, mask, zeroable, subtarget, dag);
		if (v.IsValid)
			return v;
		// See if we can use SSE4A Extraction / Insertion.
		if (subtarget.HasSSE4A)
		{
			let v = LowerShuffleWithSSE4A(loc, MVT.v16i8, v1, v2, mask, zeroable, dag);
			if (v.IsValid)
				return v;
		}
		int numV2Elements = CountIf(mask, scope (m) => m >= 16);
		// For single-input shuffles, there are some nicer lowering tricks we can use.
		if (numV2Elements == 0)
		{
			// Check for being able to broadcast a single element.
			let broadcast = LowerShuffleAsBroadcast(loc, MVT.v16i8, v1, v2, mask, subtarget, dag);
			if (broadcast.IsValid)
				return broadcast;
			// Try to use bit rotation instructions.
			let rotate = LowerShuffleAsBitRotate(loc, MVT.v16i8, v1, mask, subtarget, dag);
			if (rotate.IsValid)
				return rotate;
			let v = LowerShuffleWithUNPCK(loc, MVT.v16i8, v1, v2, mask, dag);
			if (v.IsValid)
				return v;
			// Check whether we can widen this to an i16 shuffle by duplicating bytes.
			// Notably, this handles splat and partial-splat shuffles more efficiently.
			// However, it only makes sense if the pre-duplication shuffle simplifies
			// things significantly. Currently, this means we need to be able to
			// express the pre-duplication shuffle as an i16 shuffle.
			// FIXME: We should check for other patterns which can be widened into an
			// i16 shuffle as well.
			bool CanWidenViaDuplication(Span<int32> mask)
			{
				for (int i = 0; i < 16; i += 2)
				{
					if ((mask[i] >= 0) && (mask[i + 1] >= 0) && (mask[i] != mask[i + 1]))
						return false;
				}
				return true;
			}
			SDValue TryToWidenViaDuplication()
			{
				if (!CanWidenViaDuplication(mask))
					return default;
				let loInputs = scope List<int32>();
				CopyIf(mask, loInputs, scope (m) => (m >= 0) && (m < 8));
				loInputs.Sort();
				Unique(loInputs);
				let hiInputs = scope List<int32>();
				CopyIf(mask, hiInputs, scope (m) => m >= 8);
				hiInputs.Sort();
				Unique(hiInputs);
				let targetLo = loInputs.Count >= hiInputs.Count;
				let inPlaceInputs = targetLo ? loInputs : hiInputs;
				let movingInputs = targetLo ? hiInputs : loInputs;
				int32[?] preDupI16Shuffle = .(-1, -1, -1, -1, -1, -1, -1, -1);
				let laneMap = scope Dictionary<int, int>();
				for (let i in inPlaceInputs)
				{
					preDupI16Shuffle[i / 2] = i / 2;
					laneMap[i] = i;
				}
				int j = targetLo ? 0 : 4;
				int je = j + 4;
				let ie = movingInputs.Count;
				for (int i = 0; i < ie; i++)
				{
					// Check if j is already a shuffle of this input. This happens when
					// there are two adjacent bytes after we move the low one.
					if (preDupI16Shuffle[j] != (movingInputs[i] / 2))
					{
						// If we haven't yet mapped the input, search for a slot into which
						// we can map it.
						while ((j < je) && (preDupI16Shuffle[j] >= 0))
							j++;
						if (j == je)
							return default;
						// Map this input with the i16 shuffle.
						preDupI16Shuffle[j] = movingInputs[i] / 2;
					}
					// Update the lane map based on the mapping we ended up with.
					laneMap[movingInputs[i]] = (2 * j) + (movingInputs[i] % 2);
				}
				v1 = dag.GetBitcast(MVT.v16i8, dag.GetVectorShuffle(MVT.v8i16, loc, dag.GetBitcast(MVT.v8i16, v1), dag.GetUndef(MVT.v8i16), preDupI16Shuffle));
				// Unpack the bytes to form the i16s that will be shuffled into place.
				var evenInUse = false;
				var oddInUse = false;
				for (int i = 0; i < 16; i += 2)
				{
					evenInUse |= mask[i + 0] >= 0;
					oddInUse |= mask[i + 1] >= 0;
					if (evenInUse && oddInUse)
						break;
				}
				v1 = dag.GetNode(targetLo ? X86ISD.UNPCKL : X86ISD.UNPCKH, loc, MVT.v16i8, evenInUse ? v1 : dag.GetUndef(MVT.v16i8), oddInUse ?
					v1 : dag.GetUndef(MVT.v16i8));
				int32[?] postDupI16Shuffle = .(-1, -1, -1, -1, -1, -1, -1, -1);
				for (int i = 0; i < 16; i++)
				{
					if (mask[i] >= 0)
					{
						int mappedMask = laneMap[mask[i]] - (targetLo ? 0 : 8);
						if (postDupI16Shuffle[i / 2] < 0)
							postDupI16Shuffle[i / 2] = (.)mappedMask;
						else
						{
						}
					}
				}
				return dag.GetBitcast(MVT.v16i8, dag.GetVectorShuffle(MVT.v8i16, loc, dag.GetBitcast(MVT.v8i16, v1), dag.GetUndef(MVT.v8i16), postDupI16Shuffle));
			}
			let v = TryToWidenViaDuplication();
			if (v.IsValid)
				return v;
		}
		let masked = LowerShuffleAsBitMask(loc, MVT.v16i8, v1, v2, mask, zeroable, subtarget, dag);
		if (masked.IsValid)
			return masked;
		// Use dedicated unpack instructions for masks that match their pattern.
		let v = LowerShuffleWithUNPCK(loc, MVT.v16i8, v1, v2, mask, dag);
		if (v.IsValid)
			return v;
		// Try to use byte shift instructions to mask.
		let v = LowerShuffleAsByteShiftMask(loc, MVT.v16i8, v1, v2, mask, zeroable, subtarget, dag);
		if (v.IsValid)
			return v;
		// Check for compaction patterns.
		let isSingleInput = v2.IsUndef;
		let numEvenDrops = CanLowerByDroppingElements(mask, true, isSingleInput);
		// Check for SSSE3 which lets us lower all v16i8 shuffles much more directly
		// with PSHUFB. It is important to do this before we attempt to generate any
		// blends but after all of the single-input lowerings. If the single input
		// lowerings can find an instruction sequence that is faster than a PSHUFB, we
		// want to preserve that and we can DAG combine any longer sequences into
		// a PSHUFB in the end. But once we start blending from multiple inputs,
		// the complexity of DAG combining bad patterns back into PSHUFB is too high,
		// and there are *very* few patterns that would actually be faster than the
		// PSHUFB approach because of its ability to zero lanes.
		// If the mask is a binary compaction, we can more efficiently perform this
		// as a PACKUS(AND(),AND()) - which is quicker than UNPACK(PSHUFB(),PSHUFB()).
		// FIXME: The only exceptions to the above are blends which are exact
		// interleavings with direct instructions supporting them. We currently don't
		// handle those well here.
		if (subtarget.HasSSSE3 && (isSingleInput || (numEvenDrops != 1)))
		{
			var v1InUse = false;
			var v2InUse = false;
			let pshufb = LowerShuffleAsBlendOfPSHUFBs(loc, MVT.v16i8, v1, v2, mask, zeroable, dag, ref v1InUse, ref v2InUse);
			// If both V1 and V2 are in use and we can use a direct blend or an unpack,
			// do so. This avoids using them to handle blends-with-zero which is
			// important as a single pshufb is significantly faster for that.
			if (v1InUse && v2InUse)
			{
				if (subtarget.HasSSE41)
				{
					let blend = LowerShuffleAsBlend(loc, MVT.v16i8, v1, v2, mask, zeroable, subtarget, dag);
					if (blend.IsValid)
						return blend;
				}
				// We can use an unpack to do the blending rather than an or in some
				// cases. Even though the or may be (very minorly) more efficient, we
				// preference this lowering because there are common cases where part of
				// the complexity of the shuffles goes away when we do the final blend as
				// an unpack.
				// FIXME: It might be worth trying to detect if the unpack-feeding
				// shuffles will both be pshufb, in which case we shouldn't bother with
				// this.
				let unpack = LowerShuffleAsPermuteAndUnpack(loc, MVT.v16i8, v1, v2, mask, subtarget, dag);
				if (unpack.IsValid)
					return unpack;
				// AVX512VBMI can lower to VPERMB (non-VLX will pad to v64i8).
				if (subtarget.HasVBMI)
					return LowerShuffleWithPERMV(loc, MVT.v16i8, mask, v1, v2, subtarget, dag);
				// If we have XOP we can use one VPPERM instead of multiple PSHUFBs.
				if (subtarget.HasXOP)
				{
					let maskNode = GetConstVector(mask, MVT.v16i8, dag, loc, true);
					return dag.GetNode(X86ISD.VPPERM, loc, MVT.v16i8, v1, v2, maskNode);
				}
				// Use PALIGNR+Permute if possible - permute might become PSHUFB but the
				// PALIGNR will be cheaper than the second PSHUFB+OR.
				let v = LowerShuffleAsByteRotateAndPermute(loc, MVT.v16i8, v1, v2, mask, subtarget, dag);
				if (v.IsValid)
					return v;
			}
			return pshufb;
		}
		// There are special ways we can lower some single-element blends.
		if (numV2Elements == 1)
		{
			let v = LowerShuffleAsElementInsertion(loc, MVT.v16i8, v1, v2, mask, zeroable, subtarget, dag);
			if (v.IsValid)
				return v;
		}
		let blend = LowerShuffleAsBitBlend(loc, MVT.v16i8, v1, v2, mask, dag);
		if (blend.IsValid)
			return blend;
		// Check whether a compaction lowering can be done. This handles shuffles
		// which take every Nth element for some even N. See the helper function for
		// details.
		// We special case these as they can be particularly efficiently handled with
		// the PACKUSB instruction on x86 and they show up in common patterns of
		// rearranging bytes to truncate wide elements.
		if (numEvenDrops != 0)
		{
			// NumEvenDrops is the power of two stride of the elements. Another way of
			// thinking about it is that we need to drop the even elements this many
			// times to get the original input.
			// First we need to zero all the dropped bytes.
			let wordClearOps = scope List<SDValue>()..Resize(8, dag.GetConstant(0, loc, MVT.i16));
			for (int i = 0; i != 8; i += 1 << (numEvenDrops - 1))
				wordClearOps[i] = dag.GetConstant(0xFF, loc, MVT.i16);
			let wordClearMask = dag.GetBuildVector(MVT.v8i16, loc, wordClearOps);
			v1 = dag.GetNode(ISD.AND, loc, MVT.v8i16, dag.GetBitcast(MVT.v8i16, v1), wordClearMask);
			if (!isSingleInput)
				v2 = dag.GetNode(ISD.AND, loc, MVT.v8i16, dag.GetBitcast(MVT.v8i16, v2), wordClearMask);
			// Now pack things back together.
			var result = dag.GetNode(X86ISD.PACKUS, loc, MVT.v16i8, v1, isSingleInput ? v1 : v2);
			for (int i = 1; i < numEvenDrops; i++)
			{
				result = dag.GetBitcast(MVT.v8i16, result);
				result = dag.GetNode(X86ISD.PACKUS, loc, MVT.v16i8, result, result);
			}
			return result;
		}
		let numOddDrops = CanLowerByDroppingElements(mask, false, isSingleInput);
		if (numOddDrops == 1)
		{
			v1 = dag.GetNode(X86ISD.VSRLI, loc, MVT.v8i16, dag.GetBitcast(MVT.v8i16, v1), dag.GetTargetConstant(8, loc, MVT.i8));
			if (!isSingleInput)
				v2 = dag.GetNode(X86ISD.VSRLI, loc, MVT.v8i16, dag.GetBitcast(MVT.v8i16, v2), dag.GetTargetConstant(8, loc, MVT.i8));
			return dag.GetNode(X86ISD.PACKUS, loc, MVT.v16i8, v1, isSingleInput ? v1 : v2);
		}
		// Handle multi-input cases by blending/unpacking single-input shuffles.
		if (numV2Elements > 0)
			return LowerShuffleAsDecomposedShuffleMerge(loc, MVT.v16i8, v1, v2, mask, zeroable, subtarget, dag);
		// The fallback path for single-input shuffles widens this into two v8i16
		// vectors with unpacks, shuffles those, and then pulls them back together
		// with a pack.
		let v = v1;
		int32[8] loBlendMask = .(-1, -1, -1, -1, -1, -1, -1, -1);
		int32[8] hiBlendMask = .(-1, -1, -1, -1, -1, -1, -1, -1);
		for (int i = 0; i < 16; i++)
		{
			if (mask[i] < 0)
				continue;
			if (i < 8)
				loBlendMask[i] = mask[i];
			else
				hiBlendMask[i % 8] = mask[i];
		}
		SDValue vLoHalf = default;
		SDValue vHiHalf = default;
		// Check if any of the odd lanes in the v16i8 are used. If not, we can mask
		// them out and avoid using UNPCK{L,H} to extract the elements of V as
		// i16s.
		if (NoneOf(loBlendMask, scope (m) => (m >= 0) && ((m % 2) == 1)) && NoneOf(hiBlendMask, scope (m) => (m >= 0) && ((m % 2) == 1)))
		{
			// Use a mask to drop the high bytes.
			vLoHalf = dag.GetBitcast(MVT.v8i16, v);
			vLoHalf = dag.GetNode(ISD.AND, loc, MVT.v8i16, vLoHalf, dag.GetConstant(0x00FF, loc, MVT.v8i16));
			// This will be a single vector shuffle instead of a blend so nuke VHiHalf.
			vHiHalf = dag.GetUndef(MVT.v8i16);
			// Squash the masks to point directly into VLoHalf.
			for (var m in ref loBlendMask)
			{
				if (m >= 0)
					m /= 2;
			}
			for (var m in ref hiBlendMask)
			{
				if (m >= 0)
					m /= 2;
			}
		}
		else
		{
			// Otherwise just unpack the low half of V into VLoHalf and the high half into
			// VHiHalf so that we can blend them as i16s.
			let zero = GetZeroVector(MVT.v16i8, subtarget, dag, loc);
			vLoHalf = dag.GetBitcast(MVT.v8i16, dag.GetNode(X86ISD.UNPCKL, loc, MVT.v16i8, v, zero));
			vHiHalf = dag.GetBitcast(MVT.v8i16, dag.GetNode(X86ISD.UNPCKH, loc, MVT.v16i8, v, zero));
		}
		let loV = dag.GetVectorShuffle(MVT.v8i16, loc, vLoHalf, vHiHalf, loBlendMask);
		let hiV = dag.GetVectorShuffle(MVT.v8i16, loc, vLoHalf, vHiHalf, hiBlendMask);
		return dag.GetNode(X86ISD.PACKUS, loc, MVT.v16i8, loV, hiV);
	}

	/// Dispatching routine to lower various 128-bit x86 vector shuffles.
	/// This routine breaks down the specific type of 128-bit shuffle and
	/// dispatches to the lowering routines accordingly.
	static SDValue Lower128BitShuffle(SDLoc loc, Span<int32> mask, MVT type, SDValue v1, SDValue v2, APInt zeroable, X86Subtarget subtarget, SelectionDAG dag)
	{
		var v1;
		var v2;
		if (type == MVT.v8bf16)
		{
			v1 = dag.GetBitcast(MVT.v8i16, v1);
			v2 = dag.GetBitcast(MVT.v8i16, v2);
			return dag.GetBitcast(type, dag.GetVectorShuffle(MVT.v8i16, loc, v1, v2, mask));
		}
		switch (type)
		{
		case MVT.v2i64:
			return LowerV2I64Shuffle(loc, mask, zeroable, v1, v2, subtarget, dag);
		case MVT.v2f64:
			return LowerV2F64Shuffle(loc, mask, zeroable, v1, v2, subtarget, dag);
		case MVT.v4i32:
			return LowerV4I32Shuffle(loc, mask, zeroable, v1, v2, subtarget, dag);
		case MVT.v4f32:
			return LowerV4F32Shuffle(loc, mask, zeroable, v1, v2, subtarget, dag);
		case MVT.v8i16:
			return LowerV8I16Shuffle(loc, mask, zeroable, v1, v2, subtarget, dag);
		case MVT.v8f16:
			return LowerV8F16Shuffle(loc, mask, zeroable, v1, v2, subtarget, dag);
		case MVT.v16i8:
			return LowerV16I8Shuffle(loc, mask, zeroable, v1, v2, subtarget, dag);
		default:
			Runtime.FatalError("Unimplemented!");
		}
	}
}
