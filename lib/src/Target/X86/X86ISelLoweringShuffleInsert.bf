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
